/-
Inner pairs read on the cappings of the diagrams that realise them.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DiagramPushforward
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedPartners
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.SelectedPartners
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.OuterPairs
import Canon.Lemmas.FloerTheory.SuturedRefined.OuterSelection
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Upper
import Canon.Lemmas.Sutured.CappedDiagram.Pullback
import Canon.Lemmas.Sutured.Moves.Transport

/-!
# Inner pairs and the cappings of their realisations

A balanced diagram that realises an inner pair of a capped surface can itself be capped off so
that the closed surfaces are diffeomorphic by a map that carries the pair to the capped circles
and keeps the basepoint.  When classes of crossings depend on the curves only, the outer
generators of the pair go to the outer generators of the capping, so they are closed under the hat
classes and have selected partners there.

## Main results

* `FarFloer.Sutured.Nodes.range_range_comp_eq_of_circleSet_eq`: circles from their points.
* `FarFloer.Sutured.Nodes.exists_generator_image`: generators and classes follow a diffeomorphism
  that carries circles to circles.
* `FarFloer.Sutured.Nodes.exists_capping_of_isRealisedBy`: the capping of a realisation.
* `FarFloer.Sutured.Nodes.isClassClosed_pairOuter`: the outer generators of a pair are closed.
* `FarFloer.Sutured.Nodes.exists_capping_pairOuter`: they have partners on a capping.
-/

open Set Function HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FarFloer.Based (BasedDiagram cappedDiagram cappingOfSubset)
open FarFloer.Based.Isotopy (withCircles)
open FloerAnalysis.Transport (exists_equiv_of_range_eq injective_range_of_disjoint)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured.Nodes

/-- Disjoint embedded circles with the points of the images of others are these images. -/
theorem range_range_comp_eq_of_circleSet_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [T2Space Y] (f : X ≃ₜ Y) {n m : ℕ}
    {a : Fin n → Circle → X} {a' : Fin m → Circle → Y}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (ha' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hd' : Pairwise fun i j => Disjoint (range (a' i)) (range (a' j)))
    (h : circleSet a' = f '' circleSet a) :
    range (fun i => range (f ∘ a i)) = range (range ∘ a') := by
  have hea : ∀ i, Topology.IsEmbedding (f ∘ a i) := fun i =>
    f.isEmbedding.comp (ha i).isEmbedding
  have hdf := SmallIsotopy.pairwise_disjoint_comp f.injective hd
  have h' : circleSet a' = circleSet fun i => f ∘ a i :=
    h.trans (Manifold3.circleSet_comp _ _).symm
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := SmallIsotopy.exists_range_eq_of_circleSet_eq (fun i => (ha' i).isEmbedding)
      hea hd' hdf h'.symm i
    exact ⟨j, hj.symm⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := SmallIsotopy.exists_range_eq_of_circleSet_eq hea
      (fun i => (ha' i).isEmbedding) hdf hd' h' i
    exact ⟨j, hj.symm⟩

/-- **Generators and classes follow a diffeomorphism** that carries the circles of a based
diagram onto those of another. -/
theorem exists_generator_image {P Q : BasedDiagram}
    (f : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface)
    (hl : range (fun i => range (f ∘ P.lower i)) = range (range ∘ Q.lower))
    (hu : range (fun i => range (f ∘ P.upper i)) = range (range ∘ Q.upper)) :
    ∃ g : P.Generator → Q.Generator,
      (∀ z, SymmetricProductSpace.points (g z).1 = (SymmetricProductSpace.points z.1).map f) ∧
      ∀ u v : P.Generator,
        WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper))
            (u : SymmetricProductSpace P.Surface P.d) v →
          Nonempty (WhitneyClass (torus (range ∘ Q.lower)) (torus (range ∘ Q.upper))
            (g u : SymmetricProductSpace Q.Surface Q.d) (g v).1) := by
  suffices H : ∃ Φ : C(SymmetricProductSpace P.Surface P.d, SymmetricProductSpace Q.Surface Q.d),
      MapsTo Φ (torus (range ∘ P.lower)) (torus (range ∘ Q.lower)) ∧
      MapsTo Φ (torus (range ∘ P.upper)) (torus (range ∘ Q.upper)) ∧
      ∀ s, SymmetricProductSpace.points (Φ s) = (SymmetricProductSpace.points s).map f by
    obtain ⟨Φ, hA, hB, hpts⟩ := H
    refine ⟨fun z => ⟨Φ z.1, hA z.2.1, hB z.2.2⟩, fun z => hpts z.1, fun u v φ => ?_⟩
    induction φ using Quot.ind with
    | mk w =>
      exact ⟨Quot.mk _ ⟨Φ.comp w.1, MaslovTransport.isWhitneyDisk_comp Φ hA hB rfl rfl w.2⟩⟩
  have key : ∀ {n m : ℕ} {c : Fin n → Circle → P.Surface} {c' : Fin m → Circle → Q.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      (Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) →
      range (fun i => range (f ∘ c i)) = range (range ∘ c') →
      ∃ τ : Fin m ≃ Fin n, ∀ j, range (c' j) = f '' range (c (τ j)) := by
    intro n m c c' hc hc' h
    obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (injective_range_of_disjoint
      (γ := fun i => f ∘ c i) (SmallIsotopy.pairwise_disjoint_comp f.injective hc))
      (injective_range_of_disjoint hc') h
    exact ⟨τ, fun j => (hτ j).trans (range_comp f _)⟩
  obtain ⟨τ, hτ⟩ := key P.lower_disjoint Q.lower_disjoint hl
  obtain ⟨υ, hυ⟩ := key P.upper_disjoint Q.upper_disjoint hu
  obtain ⟨g', k', d', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi', hwn', hlc',
    huc'⟩ := Q
  obtain rfl : d' = P.d := Fin.equiv_iff_eq.1 ⟨τ⟩
  refine ⟨SymFamily.symmetricMap f, ?_, ?_, fun s => rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨fun j => f (q (τ j)), fun j => (hτ j).symm.subset (mem_image_of_mem f (hq (τ j))), ?_⟩
    exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ.symm, funext fun k => by simp⟩).trans
      (SymFamily.symmetricMap_mk f q).symm
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨fun j => f (q (υ j)), fun j => (hυ j).symm.subset (mem_image_of_mem f (hq (υ j))), ?_⟩
    exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨υ.symm, funext fun k => by simp⟩).trans
      (SymFamily.symmetricMap_mk f q).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {p : CirclePair (cappedDiagram C hs)}

/-- A diagram that realises an inner pair has circles. -/
theorem IsRealisedBy.size_pos (hE : IsRealisedBy p E) : 0 < E.size := by
  by_contra hn
  have hz : ∀ _ : Fin E.size, False := fun i => hn (i.pos)
  have hne : (E.inclusion '' circleSet E.lower).Nonempty := by
    rw [hE.lower]
    exact ((show (circleSet p.1).Nonempty from ⟨_, mem_iUnion.2 ⟨⟨0, hs⟩, mem_range_self 1⟩⟩).image
      _).image _
  obtain ⟨_, x, hx, -⟩ := hne
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  exact hz i

/-- The circles of a realisation lie in the domain of the capping and are those of the pair. -/
theorem image_circleSet_eq
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (hE : IsRealisedBy p E)
    {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (he : ∀ x, D.inclusion (e x) = E.inclusion x) :
    (e '' circleSet E.lower ⊆ C.map.source ∧ C.map '' (e '' circleSet E.lower) = circleSet p.1) ∧
      e '' circleSet E.upper ⊆ C.map.source ∧
        C.map '' (e '' circleSet E.upper) = circleSet p.2 := by
  have key : ∀ (A : Set E.Surface) (B : Set C.Closed), Disjoint C.map.targetᶜ B →
      E.inclusion '' A = D.inclusion '' (C.map.symm '' B) →
      e '' A ⊆ C.map.source ∧ C.map '' (e '' A) = B := by
    intro A B hB h
    have hBt : B ⊆ C.map.target := disjoint_compl_left_iff_subset.1 hB
    have hA : e '' A = C.map.symm '' B := D.isEmbedding.injective.image_injective (by
      rw [← h, image_image]
      exact image_congr fun x _ => he x)
    refine ⟨hA ▸ image_subset_iff.2 fun y hy => C.map.map_target (hBt hy), ?_⟩
    rw [hA, image_image]
    exact (image_congr fun y hy => C.map.right_inv (hBt hy)).trans (image_id' B)
  obtain ⟨h1, h2⟩ := disjoint_union_right.1 hp.disjoint
  exact ⟨key _ _ h1 hE.lower, key _ _ h2 hE.upper⟩

/-- **The capping of a realisation**: the pair goes to the capped circles of the realising
diagram by a pointed diffeomorphism over the identification of the surfaces. -/
theorem exists_capping_of_isRealisedBy [Nonempty E.Surface]
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (hE : IsRealisedBy p E)
    (hs' : 0 < E.size) {K₀ : Set E.Surface} (hK₀ : IsCompact K₀)
    (hsrc : ∀ x ∈ K₀, E.inclusion x ∈ D.inclusion '' C.map.source) :
    ∃ (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (C₀ : E.Capping K₀)
      (f : C.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C₀.Closed),
      (∀ x, D.inclusion (e x) = E.inclusion x) ∧
      (∀ x ∈ C₀.map.source, e x ∈ C.map.source ∧ C₀.map x = f (C.map (e x))) ∧
      (withCircles hp.lower hp.upper hp.crosses).IsPointedDiffeomorphism
        (cappedDiagram C₀ hs') f ∧ (cappedDiagram C₀ hs').IsAdmissible := by
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E D hE.range_inclusion.symm
  obtain ⟨⟨hls, hlp⟩, hus, hup⟩ := image_circleSet_eq hp hE he
  -- the capping around the circles and the given set
  set K' : Set D.Surface := e '' (circleSet E.lower ∪ circleSet E.upper ∪ K₀)
  have hK' : IsCompact K' := ((((E.isCompact_iUnion_range E.isCurveFamily_lower).union
    (E.isCompact_iUnion_range E.isCurveFamily_upper))).union hK₀).image e.continuous
  have hsub : K' ⊆ C.map.source := by
    simp only [K', image_union]
    refine union_subset (union_subset hls hus) (image_subset_iff.2 fun x hx => ?_)
    obtain ⟨y, hy, hyx⟩ := hsrc x hx
    rwa [mem_preimage, D.isEmbedding.injective ((he x).trans hyx.symm)]
  let C' : D.Capping K' :=
    { Closed := C.Closed
      map := C.map
      isCapOff :=
        ⟨union_subset hsub (subset_union_right.trans C.isCapOff.subset_source),
          C.isCapOff.isCompact_closure, C.isCapOff.mdifferentiableOn,
          C.isCapOff.mdifferentiableOn_symm, C.isCapOff.isConnected_compl,
          C.isCapOff.interior_compl_nonempty⟩
      base := C.base
      base_notMem := C.base_notMem }
  have hcirc : ∀ i, range (e ∘ E.lower i) ∪ range (e ∘ E.upper i) ⊆ K' := fun i => by
    rw [range_comp, range_comp, ← image_union]
    exact image_mono ((union_subset_union (subset_iUnion (fun i => range (E.lower i)) i)
      (subset_iUnion (fun i => range (E.upper i)) i)).trans subset_union_left)
  obtain ⟨C₁, f, hdet, hbase, -, -, hpt⟩ :=
    BalancedDiagram.exists_capping_of_range_eq e he hE.range_inclusion.symm hK' hcirc C'
  let C₀ : E.Capping K₀ := cappingOfSubset C₁ fun x hx =>
    show e x ∈ K' from mem_image_of_mem e (Or.inr hx)
  have hset : ∀ (c : Fin E.size → Circle → E.Surface) (B : Set C.Closed),
      (∀ i, range (c i) ⊆ C₁.map.source) → C.map '' (e '' circleSet c) = B →
      circleSet (fun i => C₁.map ∘ c i) = f '' B := by
    intro c B hc h
    rw [← h, Manifold3.circleSet_comp, image_image, image_image]
    exact image_congr fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (hpt x (hc i hi)).2
  have hl0 := hset _ _ C₁.lower_mem_source hlp
  have hu0 := hset _ _ C₁.upper_mem_source hup
  have hl1 := range_range_comp_eq_of_circleSet_eq f.toHomeomorph hp.lower.isSmoothEmbedding
    C₁.lower_isSmoothEmbedding hp.lower.disjoint C₁.lower_disjoint hl0
  have hu1 := range_range_comp_eq_of_circleSet_eq f.toHomeomorph hp.upper.isSmoothEmbedding
    C₁.upper_isSmoothEmbedding hp.upper.disjoint C₁.upper_disjoint hu0
  have hor : IsOrientationPreservingOn f univ := fun x _ => hdet x
  have hw : f '' range (withCircles hp.lower hp.upper hp.crosses).w =
      range (cappedDiagram C₀ hs').w := by
    show f '' range ![C.base] = range ![C₁.base]
    rw [show C₁.base = f C.base from hbase.symm]
    simp
  refine ⟨e, C₀, f, he, hpt, ⟨hor, hl1, hu1, hw⟩, ?_⟩
  -- admissibility, from that of the pair
  have hadm := (withCircles hp.lower hp.upper hp.crosses).isAdmissible_pushforward f hor
    hp.admissible
  show Manifold3.IsAdmissibleDiagram univ (cappedDiagram C₀ hs').lower
    (cappedDiagram C₀ hs').upper (range (cappedDiagram C₀ hs').w)
  rw [← hw, ← range_comp]
  exact _root_.Sutured.isAdmissibleDiagram_congr
    (hl0.trans (Manifold3.circleSet_comp _ _).symm)
    (hu0.trans (Manifold3.circleSet_comp _ _).symm) hadm

variable {S : DecomposingSurface γ}
  (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
    A.HasClassAt P s → B.HasClassAt P s)

include hfield

/-- A generator of an inner pair is outer exactly when the generator with the same crossings of
a realisation is. -/
theorem mem_pairOuter_iff [Nonempty E.Surface]
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (hE : IsRealisedBy p E)
    {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} {K₀ : Set E.Surface} {C₀ : E.Capping K₀}
    {f : C.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C₀.Closed}
    (he : ∀ x, D.inclusion (e x) = E.inclusion x)
    (hpt : ∀ x ∈ C₀.map.source, e x ∈ C.map.source ∧ C₀.map x = f (C.map (e x)))
    (z : (withCircles hp.lower hp.upper hp.crosses).Generator) (x : E.Generator)
    (hzx : SymmetricProductSpace.points (C₀.generatorEquiv x).1 =
      (SymmetricProductSpace.points z.1).map f) :
    z ∈ pairOuter S hp ↔ x ∈ outerGenerators S E := by
  obtain ⟨r, hr⟩ := SymmetricProductSpace.mk_surjective (x : E.SymProduct)
  obtain ⟨σ, -, hσ, -, hrinj⟩ := E.exists_perm_mem_circles hr
  have hrs : ∀ k, r k ∈ C₀.map.source := fun k => C₀.lower_mem_source _ (hσ k)
  have hP : ∀ q : Fin D.size → C.Closed,
      (SymmetricProductSpace.mk q : SymmetricProductSpace C.Closed D.size) = z.1 →
        range (D.inclusion ∘ C.map.symm ∘ q) = range (E.inclusion ∘ r) := by
    intro q hq
    have hq' : range q = range fun k => C.map (e (r k)) := by
      refine (show Injective (f : C.Closed → C₀.Closed) from f.injective).image_injective ?_
      rw [← range_comp, ← range_comp]
      ext y
      have h1 : y ∈ SymmetricProductSpace.points (C₀.generatorEquiv x).1 ↔
          ∃ k, C₀.map (r k) = y := by
        rw [BalancedDiagram.Capping.coe_generatorEquiv, ← hr]
        show y ∈ (SymmetricProductSpace.points (SymmetricProductSpace.mk r)).map C₀.map ↔ _
        simp [Multiset.mem_map, SymmetricProductSpace.mem_points_mk]
      have h2 : y ∈ (SymmetricProductSpace.points z.1).map f ↔ ∃ k, f (q k) = y := by
        rw [← hq]
        simp [Multiset.mem_map, SymmetricProductSpace.mem_points_mk]
      rw [hzx, h2] at h1
      exact h1.trans (exists_congr fun k => by rw [(hpt _ (hrs k)).2]; rfl)
    rw [← comp_assoc, range_comp (D.inclusion ∘ C.map.symm), hq', ← range_comp]
    refine congrArg range (funext fun k => ?_)
    show D.inclusion (C.map.symm (C.map (e (r k)))) = E.inclusion (r k)
    rw [C.map.left_inv (hpt _ (hrs k)).1, he]
  refine ⟨fun hz s hs => ?_, fun hx E' hE' q hq s hcl => ?_⟩
  · obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective z.1
    exact hz E hE q hq s ⟨x, r, hr, (hP q hq).symm, hs⟩
  · have hsame : E'.SameCurves E :=
      ⟨hE.range_inclusion.trans hE'.range_inclusion.symm, hE.lower.trans hE'.lower.symm,
        hE.upper.trans hE'.upper.symm⟩
    obtain ⟨x', r', hr', hrr, hs⟩ := hfield hsame hcl
    obtain ⟨-, -, -, -, hinj⟩ := E.exists_perm_mem_circles hr'
    rw [hP q hq, range_comp, range_comp] at hrr
    obtain rfl : x' = x := Subtype.ext (hr'.symm.trans
      ((SmallIsotopy.mk_eq_mk_of_range_eq hinj hrinj
        (E.isEmbedding.injective.image_injective hrr)).trans hr))
    exact hx s hs

/-- **The outer generators of an inner pair are closed** under the hat classes. -/
theorem isClassClosed_pairOuter (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) :
    IsClassClosed (pairOuter S hp) := by
  by_cases hex : ∃ E, IsRealisedBy p E
  swap
  · exact fun u v _ _ => iff_of_true (fun E hE => absurd ⟨E, hE⟩ hex)
      fun E hE => absurd ⟨E, hE⟩ hex
  obtain ⟨E, hE⟩ := hex
  have hs' := hE.size_pos
  have : Nonempty E.Surface := ⟨E.lower ⟨0, hs'⟩ 1⟩
  obtain ⟨e, C₀, f, he, hpt, hf, -⟩ := exists_capping_of_isRealisedBy hp hE hs' isCompact_empty
    fun x hx => absurd hx (notMem_empty x)
  obtain ⟨g, hg, hcl⟩ := exists_generator_image (P := withCircles hp.lower hp.upper hp.crosses)
    (Q := cappedDiagram C₀ hs') f hf.2.1 hf.2.2.1
  intro u v φ _
  obtain ⟨ψ⟩ := hcl u v φ
  obtain ⟨x, hx⟩ := C₀.generatorEquiv.surjective (g u)
  obtain ⟨y, hy⟩ := C₀.generatorEquiv.surjective (g v)
  rw [mem_pairOuter_iff hfield hp hE he hpt u x (by rw [hx]; exact hg u),
    mem_pairOuter_iff hfield hp hE he hpt v y (by rw [hy]; exact hg v)]
  rw [← hx, ← hy] at ψ
  obtain ⟨s, hsx, hsy⟩ := exists_isGeneratorSpinc_of_capped_class C₀ ψ
  exact mem_outerGenerators_congr hsx hsy

/-- **The bridge to a capping of a realisation.**  The outer generators of an inner pair and
those of the realising diagram on a suitable capping are selected partners in both directions. -/
theorem exists_capping_pairOuter [Nonempty E.Surface]
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (hE : IsRealisedBy p E)
    (hs' : 0 < E.size) {K₀ : Set E.Surface} (hK₀ : IsCompact K₀)
    (hsrc : ∀ x ∈ K₀, E.inclusion x ∈ D.inclusion '' C.map.source) :
    ∃ C₀ : E.Capping K₀,
      HasSelectedPartners (withCircles hp.lower hp.upper hp.crosses) (cappedDiagram C₀ hs')
          (pairOuter S hp) (cappedOuter S C₀ hs') ∧
        HasSelectedPartners (cappedDiagram C₀ hs') (withCircles hp.lower hp.upper hp.crosses)
          (cappedOuter S C₀ hs') (pairOuter S hp) := by
  obtain ⟨e, C₀, f, he, hpt, hf, hadm⟩ := exists_capping_of_isRealisedBy hp hE hs' hK₀ hsrc
  refine ⟨C₀, hasSelectedPartners_of_isPointedDiffeomorphism f hp.admissible hadm hf
    (isClassClosed_pairOuter hfield hp) (isClassClosed_cappedOuter C₀ hs') fun z w hzw => ?_⟩
  obtain ⟨x, rfl⟩ := C₀.generatorEquiv.surjective w
  rw [mem_pairOuter_iff hfield hp hE he hpt z x hzw]
  exact C₀.generatorEquiv.injective.mem_set_image.symm

end FarFloer.Sutured.Nodes

end
