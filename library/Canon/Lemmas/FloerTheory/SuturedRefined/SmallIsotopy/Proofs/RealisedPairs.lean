/-
Lemmas only: diagrams that realise pairs of families, read on the capped surface.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.OuterPairs
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.ReversedClass
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Upper
import Canon.Lemmas.FloerAnalysis.MOV.VelocityComp
import Canon.Lemmas.Sutured.Isotopy.SurfaceIdentification

/-!
# Realisations read on a capping

A diagram with the surface of a capped diagram is read on the capped surface by the identification
of the two surfaces followed by the capping.  The circles of a realised pair are then those of the
diagram, crossings are transverse on both surfaces, and each generator of the pair has a class in
the diagram.  Reversal carries all this to the interchanged pairs.

## Main results

* `FarFloer.Sutured.Nodes.exists_index_readMap`: the numbering of the circles of a realisation.
* `FarFloer.Sutured.Nodes.crosses_readMap`: crossings read on the surface of a realisation.
* `FarFloer.Sutured.Nodes.exists_hasClassAt_pair`: a generator of a realised pair has a class.
* `FarFloer.Sutured.Nodes.pairOuter_iff_of_classes`: equal classes give the same outer generators.
-/

noncomputable section

open Set Function HeegaardFloer
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FarFloer.Based (cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.Nodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {D E E' : BalancedDiagram γ}
  {K : Set D.Surface} {C : D.Capping K} {hs : 0 < D.size}
  {p q : CirclePair (cappedDiagram C hs)}

/-- The circles of an inner pair lie in the part of the surface inside the capping. -/
theorem IsInnerPair.subset_target {p : CirclePair (cappedDiagram C hs)}
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) :
    circleSet p.1 ⊆ C.map.target ∧ circleSet p.2 ⊆ C.map.target :=
  ⟨disjoint_compl_left_iff_subset.1 (disjoint_union_right.1 hp.disjoint).1,
    disjoint_compl_left_iff_subset.1 (disjoint_union_right.1 hp.disjoint).2⟩

/-- Two realisations of one pair have the same curves. -/
theorem IsRealisedBy.sameCurves (hE : IsRealisedBy p E) (hE' : IsRealisedBy p E') :
    E.SameCurves E' :=
  ⟨hE'.range_inclusion.trans hE.range_inclusion.symm, hE'.lower.trans hE.lower.symm,
    hE'.upper.trans hE.upper.symm⟩

variable (C) in
/-- The surface of `E` read on the capped surface of `D`. -/
def readMap (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) :
    OpenPartialHomeomorph E.Surface C.Closed :=
  e.toHomeomorph.toOpenPartialHomeomorph.trans C.map

variable {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}

/-- The reading reaches the part inside the capping. -/
theorem readMap_target : (readMap C e).target = C.map.target := by
  simp [readMap]

/-- The reading is smooth in both directions. -/
theorem contMDiffOn_readMap :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (readMap C e) (readMap C e).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (readMap C e).symm (readMap C e).target :=
  ⟨C.isCapOff.contMDiffOn.1.comp e.contMDiff.contMDiffOn fun _ hx => hx.2,
    e.symm.contMDiff.comp_contMDiffOn (C.isCapOff.contMDiffOn.2.mono fun _ hy => hy.1)⟩

/-- Going back keeps the points in the manifold. -/
theorem inclusion_readMap_symm (he : ∀ x, D.inclusion (e x) = E.inclusion x) (y : C.Closed) :
    E.inclusion ((readMap C e).symm y) = D.inclusion (C.map.symm y) := by
  show E.inclusion (e.symm (C.map.symm y)) = _
  rw [← he, e.apply_symm_apply]

/-- The images in the manifold, going back. -/
theorem image_readMap_symm (he : ∀ x, D.inclusion (e x) = E.inclusion x) (B : Set C.Closed) :
    E.inclusion '' ((readMap C e).symm '' B) = D.inclusion '' (C.map.symm '' B) := by
  rw [image_image, image_image]
  exact image_congr fun y _ => inclusion_readMap_symm he y

/-- A part of the surface of `E` with the image of a part inside the capping is its preimage. -/
theorem eq_readMap_symm (he : ∀ x, D.inclusion (e x) = E.inclusion x) {A : Set E.Surface}
    {B : Set C.Closed} (h : E.inclusion '' A = D.inclusion '' (C.map.symm '' B)) :
    A = (readMap C e).symm '' B :=
  E.isEmbedding.injective.image_injective (h.trans (image_readMap_symm he B).symm)

/-- The image of a preimage inside the capping is the part itself. -/
theorem readMap_image_symm {B : Set C.Closed} (hB : B ⊆ C.map.target) :
    (readMap C e).symm '' B ⊆ (readMap C e).source ∧
      readMap C e '' ((readMap C e).symm '' B) = B := by
  have hB' : B ⊆ (readMap C e).target := readMap_target (e := e) ▸ hB
  refine ⟨image_subset_iff.2 fun y hy => (readMap C e).map_target (hB' hy), ?_⟩
  rw [image_image]
  exact (image_congr fun y hy => (readMap C e).right_inv (hB' hy)).trans (image_id' B)

variable {n m : ℕ} {a : Fin n → Circle → C.Closed}

/-- Circles with the preimages of the points of others go to smooth circles with their ranges. -/
theorem exists_index_readMap (hat : circleSet a ⊆ C.map.target)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    {c : Fin m → Circle → E.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (h : circleSet c = (readMap C e).symm '' circleSet a) :
    (∀ i, range (c i) ⊆ (readMap C e).source ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (readMap C e ∘ c i)) ∧
      ∃ π : Fin m ≃ Fin n, ∀ i, range (readMap C e ∘ c i) = range (a (π i)) := by
  have := D.secondCountableTopology_surface
  set ι := readMap C e
  obtain ⟨hsrc, himg⟩ := readMap_image_symm (e := e) hat
  have hsub : ∀ i, range (c i) ⊆ ι.source := fun i =>
    (subset_iUnion (fun i => range (c i)) i).trans (h.trans_subset hsrc)
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ι ∘ c i) := fun i =>
    C.isCapOff.isSmoothEmbedding_comp ((hc i).diffeomorph_comp e)
      (range_subset_iff.2 fun t => (hsub i (mem_range_self t)).2)
  have hd : Pairwise fun i j => Disjoint (range (ι ∘ c i)) (range (ι ∘ c j)) := fun i j hij => by
    show Disjoint (range (ι ∘ c i)) (range (ι ∘ c j))
    rw [range_comp, range_comp]
    exact disjoint_image_image fun x hx y hy hxy =>
      disjoint_left.1 (hcd hij) hx (ι.injOn (hsub i hx) (hsub j hy) hxy ▸ hy)
  have hset : circleSet (fun i => ι ∘ c i) = circleSet a := by
    rw [Manifold3.circleSet_comp, h, himg]
  choose f hf using SmallIsotopy.exists_range_eq_of_circleSet_eq (fun i => (ha i).isEmbedding)
    (fun i => (hemb i).isEmbedding) had hd hset
  have hfi : Injective f := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hd hne) (mem_range_self 1)
      ((hf j).symm.subset (hij ▸ (hf i).subset (mem_range_self 1)))
  have hfs : Surjective f := fun k => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hset.symm.subset (mem_iUnion.2 ⟨k, mem_range_self 1⟩))
    refine ⟨i, by_contra fun hne => ?_⟩
    exact disjoint_left.1 (had hne) ((hf i).subset hi) (mem_range_self 1)
  exact ⟨fun i => ⟨hsub i, hemb i⟩, Equiv.ofBijective f ⟨hfi, hfs⟩, hf⟩

/-- A realisation of an inner pair has as many circles as the surface. -/
theorem IsRealisedBy.size_eq (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) : E.size = D.size := by
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E D hE.range_inclusion.symm
  obtain ⟨-, π, -⟩ := exists_index_readMap (e := e) hp.subset_target.1 hp.lower.isSmoothEmbedding
    hp.lower.disjoint E.lower_isSmoothEmbedding E.lower_pairwise_disjoint
    (eq_readMap_symm he hE.lower)
  exact Fin.equiv_iff_eq.1 ⟨π⟩

/-- Transverse families inside the capping are transverse on the surface of a realisation. -/
theorem crosses_readMap {a b : Fin D.size → Circle → C.Closed}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hx : CurveFamily.Crosses a b) (hat : circleSet a ⊆ C.map.target)
    (hbt : circleSet b ⊆ C.map.target) {c d : Fin m → Circle → E.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hd : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (d i))
    (hdd : Pairwise fun i j => Disjoint (range (d i)) (range (d j)))
    (hca : circleSet c = (readMap C e).symm '' circleSet a)
    (hdb : circleSet d = (readMap C e).symm '' circleSet b) : CurveFamily.Crosses c d := by
  obtain ⟨hc', π, hπ⟩ := exists_index_readMap hat ha had hc hcd hca
  obtain ⟨hd', ρ, hρ⟩ := exists_index_readMap hbt hb hbd hd hdd hdb
  intro i j s t hst
  set ι := readMap C e
  have hι : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι (c i s) :=
    ((contMDiffOn_readMap (C := C) (e := e)).1.contMDiffAt
      (ι.open_source.mem_nhds ((hc' i).1 (mem_range_self s)))).mdifferentiableAt (by simp)
  have hswap : ∀ x y : ℂ, ((starRingEnd ℂ) x * y).im = -((starRingEnd ℂ) y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  have key : ((starRingEnd ℂ) (velocity (ι ∘ c i) s) * velocity (ι ∘ d j) t).im ≠ 0 := by
    refine FloerAnalysis.HS.transverse_of_range_eq (hc' i).2 (hb (ρ j)) (hd' j).2 (hρ j)
      (fun s t hst' => ?_) (congrArg ι hst)
    rw [hswap, neg_ne_zero]
    refine FloerAnalysis.HS.transverse_of_range_eq (hb (ρ j)) (ha (π i)) (hc' i).2 (hπ i)
      (fun s t hst'' => ?_) hst'.symm
    rw [hswap, neg_ne_zero]
    exact hx _ _ _ _ hst''.symm
  rw [FloerAnalysis.MOV.velocity_comp_at (hc i).contMDiff hι,
    FloerAnalysis.MOV.velocity_comp_at (hd j).contMDiff (hst ▸ hι), ← hst] at key
  exact fun h0 => key ((FloerAnalysis.MOV.im_conj_mul_apply
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι (c i s) : ℂ →L[ℝ] ℂ) (velocity (c i) s)
      (velocity (d j) t)).trans (by rw [h0, mul_zero]))

/-- Two tuples of one point of a symmetric product have the same points. -/
theorem range_eq_of_mk_eq {X : Type*} [TopologicalSpace X] {k : ℕ} {r r' : Fin k → X}
    (h : (SymmetricProductSpace.mk r : SymmetricProductSpace X k) = SymmetricProductSpace.mk r') :
    range r = range r' := by
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r r').1 h
  rw [hτ, τ.surjective.range_comp]

/-- The points of a generator of a pair are distinct crossings. -/
theorem generator_points (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (x : (withCircles hp.lower hp.upper hp.crosses).Generator) {r : Fin D.size → C.Closed}
    (hr : (SymmetricProductSpace.mk r : SymmetricProductSpace C.Closed D.size) = x.1) :
    Injective r ∧ range r ⊆ circleSet p.1 ∩ circleSet p.2 := by
  obtain ⟨u, hu, hux⟩ := x.2.1
  obtain ⟨v, hv, hvx⟩ := x.2.2
  refine ⟨?_, subset_inter ?_ ?_⟩
  · have hinj : Injective u := fun i j hij => by
      by_contra hne
      exact disjoint_left.1 (hp.lower.disjoint hne) (hu i) (hij ▸ hu j)
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff u r).1 (hux.trans hr.symm)
    exact hτ ▸ hinj.comp τ.injective
  · rw [range_eq_of_mk_eq (hr.trans hux.symm)]
    exact range_subset_iff.2 fun i => mem_iUnion.2 ⟨i, hu i⟩
  · rw [range_eq_of_mk_eq (hr.trans hvx.symm)]
    exact range_subset_iff.2 fun i => mem_iUnion.2 ⟨i, hv i⟩

/-- A generator of an inner pair has a class in every realisation. -/
theorem exists_hasClassAt_pair (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (x : (withCircles hp.lower hp.upper hp.crosses).Generator)
    {r : Fin D.size → C.Closed}
    (hr : (SymmetricProductSpace.mk r : SymmetricProductSpace C.Closed D.size) = x.1) :
    ∃ s, E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r)) s := by
  have := E.t2Space_surface
  have hn := hE.size_eq hp
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E D hE.range_inclusion.symm
  set ι := readMap C e
  have key : ∀ (a : Fin D.size → Circle → C.Closed) (c : Fin E.size → Circle → E.Surface),
      (∀ i, Topology.IsEmbedding (a i)) →
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) →
      circleSet a ⊆ C.map.target → (∀ i, Topology.IsEmbedding (c i)) →
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      E.inclusion '' circleSet c = D.inclusion '' (C.map.symm '' circleSet a) →
      x.1 ∈ torus (range ∘ a) →
      (SymmetricProductSpace.mk fun k => ι.symm (r (Fin.cast hn k))) ∈ torus (range ∘ c) := by
    intro a c hae had hat hce hcd hset hxa
    obtain ⟨u, hu, hux⟩ := hxa
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r u).1 (hr.trans hux.symm)
    have hat' : ∀ i t, a i t ∈ ι.target := fun i t =>
      readMap_target (e := e) ▸ hat (mem_iUnion.2 ⟨i, t, rfl⟩)
    refine SmallIsotopy.mk_mem_torus hn (q := ι.symm ∘ r) (fun k => rfl) E.isEmbedding E.isEmbedding
      hcd (b := fun i => ι.symm ∘ a i) (fun i j hij => ?_) hce (fun i => ?_)
      (by rw [Manifold3.circleSet_comp, image_readMap_symm he, hset]) τ.symm fun k => ?_
    · show Disjoint (range (ι.symm ∘ a i)) (range (ι.symm ∘ a j))
      rw [range_comp, range_comp]
      exact disjoint_image_image fun y hy z hz hyz => by
        obtain ⟨s, rfl⟩ := hy
        obtain ⟨t, rfl⟩ := hz
        exact disjoint_left.1 (had hij) (mem_range_self s)
          (ι.symm.injOn (hat' i s) (hat' j t) hyz ▸ mem_range_self t)
    · exact (Continuous.isClosedEmbedding
        (ι.continuousOn_symm.comp_continuous (hae i).continuous (hat' i))
        fun s t hst => (hae i).injective (ι.symm.injOn (hat' i s) (hat' i t) hst)).isEmbedding
    · obtain ⟨t, ht⟩ := hu (τ.symm k)
      exact ⟨t, congrArg ι.symm (ht.trans (by simp [hτ]))⟩
  obtain ⟨hat, hbt⟩ := hp.subset_target
  let y : E.Generator := ⟨_, key p.1 E.lower (fun i => (hp.lower.isSmoothEmbedding i).isEmbedding)
      hp.lower.disjoint hat (fun i => (E.lower_isSmoothEmbedding i).isEmbedding)
      E.lower_pairwise_disjoint hE.lower x.2.1,
    key p.2 E.upper (fun i => (hp.upper.isSmoothEmbedding i).isEmbedding)
      hp.upper.disjoint hbt (fun i => (E.upper_isSmoothEmbedding i).isEmbedding)
      E.upper_pairwise_disjoint hE.upper x.2.2⟩
  obtain ⟨s, hs', -⟩ := E.existsUnique_isGeneratorSpinc y
  refine ⟨s, y, _, rfl, ?_, hs'⟩
  rw [← (finCongr hn).surjective.range_comp (D.inclusion ∘ C.map.symm ∘ r)]
  exact congrArg range (funext fun k => inclusion_readMap_symm he _)

/-- The crossings of one generator have one class. -/
theorem hasClassAt_unique {P : Set M} {s s' : γ.Spinc} (h : E.HasClassAt P s)
    (h' : E.HasClassAt P s') : s = s' := by
  obtain ⟨x, r, hr, hP, hs'⟩ := h
  obtain ⟨x', r', hr', hP', hs''⟩ := h'
  obtain ⟨-, -, -, -, hinj⟩ := E.exists_perm_mem_circles hr
  obtain ⟨-, -, -, -, hinj'⟩ := E.exists_perm_mem_circles hr'
  have hP'' := hP.trans hP'.symm
  rw [range_comp, range_comp] at hP''
  obtain rfl : x = x' := Subtype.ext (hr.symm.trans ((SmallIsotopy.mk_eq_mk_of_range_eq hinj hinj'
    (E.isEmbedding.injective.image_injective hP'')).trans hr'))
  exact (E.existsUnique_isGeneratorSpinc x).unique hs' hs''

variable {S : DecomposingSurface γ}

/-- **Equal classes give the same outer generators**: of pairs that are realised together. -/
theorem pairOuter_iff_of_classes (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q)
    (hiff : (∃ E, IsRealisedBy p E) ↔ ∃ E, IsRealisedBy q E)
    (x : (withCircles hp.lower hp.upper hp.crosses).Generator)
    (v : (withCircles hq.lower hq.upper hq.crosses).Generator) {r r' : Fin D.size → C.Closed}
    (hr : (SymmetricProductSpace.mk r : SymmetricProductSpace C.Closed D.size) = x.1)
    (hr' : (SymmetricProductSpace.mk r' : SymmetricProductSpace C.Closed D.size) = v.1)
    (h : ∀ E E', IsRealisedBy p E → IsRealisedBy q E' → ∀ s s',
      E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r)) s →
      E'.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r')) s' → s = s') :
    x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq := by
  have hrange : ∀ {u u' : Fin D.size → C.Closed},
      (SymmetricProductSpace.mk u : SymmetricProductSpace C.Closed D.size) =
        SymmetricProductSpace.mk u' →
      range (D.inclusion ∘ C.map.symm ∘ u) = range (D.inclusion ∘ C.map.symm ∘ u') :=
    fun {u u'} huu => by
      rw [← comp_assoc, range_comp, range_eq_of_mk_eq huu, ← range_comp, comp_assoc]
  constructor
  · intro hx E' hE' u hu s' hs'
    obtain ⟨E, hE⟩ := hiff.2 ⟨E', hE'⟩
    obtain ⟨s, hs⟩ := exists_hasClassAt_pair hp hE x hr
    rw [hrange (hu.trans hr'.symm)] at hs'
    exact h E E' hE hE' s s' hs hs' ▸ hx E hE r hr s hs
  · intro hv E hE u hu s hs
    obtain ⟨E', hE'⟩ := hiff.1 ⟨E, hE⟩
    obtain ⟨s', hs'⟩ := exists_hasClassAt_pair hq hE' v hr'
    rw [hrange (hu.trans hr.symm)] at hs
    exact (h E E' hE hE' s s' hs hs').symm ▸ hv E' hE' r' hr' s' hs'

/-- The capping of the reversed diagram with the same surface and base point. -/
def reversedCapping (C : D.Capping K) (hγ : γ.IsReversal γ') : (D.reversal hγ).Capping K where
  Closed := C.Closed
  map := C.map
  isCapOff := by
    have := C.isCapOff
    rwa [union_comm (⋃ i, range (D.lower i))] at this
  base := C.base
  base_notMem := C.base_notMem

/-- The interchanged pair is inner for the reversed capping. -/
theorem IsInnerPair.reversed {a b : Fin D.size → Circle → C.Closed}
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, b)) (hγ : γ.IsReversal γ') :
    IsInnerPair (cappedDiagram (reversedCapping C hγ) hs) (reversedCapping C hγ).map.targetᶜ
      (b, a) :=
  ⟨⟨hp.upper.isSmoothEmbedding, hp.upper.disjoint, hp.upper.w_notMem, hp.upper.component⟩,
    ⟨hp.lower.isSmoothEmbedding, hp.lower.disjoint, hp.lower.w_notMem, hp.lower.component⟩,
    hp.swap.crosses, hp.swap.disjoint, hp.swap.admissible⟩

/-- The reversed diagram realises the interchanged pair. -/
theorem IsRealisedBy.reversed {a b : Fin D.size → Circle → C.Closed} (hγ : γ.IsReversal γ')
    (hE : IsRealisedBy (C := C) (hs := hs) (a, b) E) :
    IsRealisedBy (C := reversedCapping C hγ) (hs := hs) (b, a) (E.reversal hγ) :=
  ⟨hE.range_inclusion, hE.upper, hE.lower⟩

/-- A diagram of the reversal gives back one of the pair. -/
theorem IsRealisedBy.of_reversed {a b : Fin D.size → Circle → C.Closed} (hγ : γ.IsReversal γ')
    {F : BalancedDiagram γ'}
    (hF : IsRealisedBy (C := reversedCapping C hγ) (hs := hs) (b, a) F) :
    IsRealisedBy (C := C) (hs := hs) (a, b) (F.reversal hγ.symm) :=
  ⟨hF.range_inclusion, hF.upper, hF.lower⟩

/-- Reversal carries classes of crossings. -/
theorem hasClassAt_reversal (hγ : γ.IsReversal γ') {P : Set M} {s : γ.Spinc}
    (h : E.HasClassAt P s) : (E.reversal hγ).HasClassAt P (spincReversal hγ s) := by
  obtain ⟨x, r, hr, hP, hs'⟩ := h
  exact ⟨⟨x.1, x.2.2, x.2.1⟩, r, hr, hP, isGeneratorSpinc_reversal hγ (x := x) rfl hs'⟩

/-- Structures with one image under reversal are equal. -/
theorem spincReversal_injective (hγ : γ.IsReversal γ') : Injective (spincReversal hγ) :=
  LeftInverse.injective (spincReversal_spincReversal hγ)

end FarFloer.Sutured.Nodes

end
