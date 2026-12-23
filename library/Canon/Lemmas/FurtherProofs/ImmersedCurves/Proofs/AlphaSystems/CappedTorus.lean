/-
The capped surface of a system of genus one is a torus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CappedOrientation
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.AlphaSystems.CurveCount
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.SphereType

/-!
# The capped surface of a system over a circle of genus one

Capped along its circles, the surface of a system is connected and keeps the loops of the arcs,
none of which separates it, so it is no sphere.  Cut curves of the capped surface pulled back,
with the circles, do not separate the surface, so they number at most its genus.  For a pointed
matched circle of genus one the capped surface is therefore a smooth torus.

These are lemmas of
`Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CappedTorus`, over fewer
files.

## Main results

* `Surface.exists_diffeomorph_torus_of_isOfType`: oriented surfaces of genus one are tori.
* `FloerTheory.BorderedUniqueness.Baer.genus_capped_le`: the bound on the genus.
* `FloerTheory.BorderedUniqueness.Baer.nonempty_diffeomorph_torus`: the torus.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves Sutured.Slides
open FurtherProofs.ImmersedCurves Surface FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace Surface

/-- An oriented smooth surface of genus one is diffeomorphic to the torus. -/
theorem exists_diffeomorph_torus_of_isOfType {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (h : IsOfType S 1 0 0) :
    Nonempty (S ≃ₘ^∞⟮𝓘(ℝ, ℂ), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)) := by
  have hS : ∀ x : S, chartAt ℂ x x ∈ StableMappingClass.Moduli.planeCoords.source :=
    fun _ => mem_univ _
  obtain ⟨hψ, hψ'⟩ := StableMappingClass.Moduli.contMDiffOn_planeCoords
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S hS
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S hS
  obtain ⟨oS, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Φ).exists
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ψ : OpenPartialHomeomorph
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace ℝ (Fin 2)) := L.toHomeomorph.toOpenPartialHomeomorph
  have hT : ∀ x : Circle × Circle,
      chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) x x ∈ ψ.source :=
    fun _ => mem_univ _
  have hL : ContMDiffOn ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ψ ψ.source := by
    rw [← modelWithCornersSelf_prod]
    exact L.contDiff.contMDiff.contMDiffOn
  have hL' : ContMDiffOn (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ ψ.symm ψ.target := by
    rw [← modelWithCornersSelf_prod]
    exact L.symm.contDiff.contMDiff.contMDiffOn
  have := Manifold.ModelChange.isManifold ((𝓡 1).prod (𝓡 1)) (𝓡 2) hL hL' (Circle × Circle) hT
  let Θ := Manifold.ModelChange.diffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) hL hL' (Circle × Circle) hT
  obtain ⟨oT, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    Surface.torusOrientation Θ).exists
  obtain ⟨e, -⟩ := exists_diffeomorph_of_isOfType oS oT (h.of_homeomorph Φ.toHomeomorph)
    (isOfType_torus.of_homeomorph Θ.toHomeomorph)
  exact ⟨(Φ.trans e).trans Θ.symm⟩

end Surface

namespace FloerTheory.BorderedUniqueness.Baer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} (A : AlphaSystem H)
  (C : Capping A.2.alpha)

/-- The loop of an arc in the capped surface is embedded. -/
theorem isEmbedding_capped_arc (i : Fin (2 * k)) :
    Topology.IsEmbedding fun s => C.incl (A.2.arc i s) := by
  refine (Continuous.isClosedEmbedding (continuous_iff_continuousAt.2 fun s => ?_)
    fun s t h => (A.2.arc_spec.1 i).1.injective
      (C.injOn_incl (A.arc_notMem_circles i s) (A.arc_notMem_circles i t) h)).isEmbedding
  exact ContinuousAt.comp (g := C.incl)
    (C.contMDiffOn_incl.continuousOn.continuousAt
      (C.isClosed_circles.isOpen_compl.mem_nhds (A.arc_notMem_circles i s)))
    (A.2.arc_spec.1 i).1.continuous.continuousAt

/-- Off the loops of the arcs, the puncture and the centres there is a connected dense set. -/
theorem exists_dense_isPreconnected :
    ∃ S : Set C.Surface, IsPreconnected S ∧ Dense S ∧
      ∀ i, Disjoint S (range fun s => C.incl (A.2.arc i s)) := by
  have := C.compactSpace
  refine ⟨_,
    (isConnected_capped_compl A C (Diffeomorph.refl 𝓘(ℝ, ℂ) C.Surface ∞) rfl).isPreconnected,
    ?_, fun i => disjoint_left.2 ?_⟩
  · have harcs : IsOpen (⋂ i, (range fun s => C.incl (A.2.arc i s))ᶜ) :=
      isOpen_iInter_of_finite fun i =>
        (isCompact_range (isEmbedding_capped_arc A C i).continuous).isClosed.isOpen_compl
    refine Dense.mono ?_ ((dense_iInter_of_isOpen (fun i =>
      (isCompact_range (isEmbedding_capped_arc A C i).continuous).isClosed.isOpen_compl) fun i =>
        Manifold.dense_compl_range_of_isEmbedding
          (isEmbedding_capped_arc A C i)).inter_of_isOpen_left
      (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ)
        ((finite_range C.centre).insert (C.incl H.puncture))) harcs)
    rintro z ⟨hz, hzQ⟩
    refine ⟨?_, fun h => hzQ (Or.inr h)⟩
    rintro (h | h)
    · exact hzQ (Or.inl h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      simp only [Diffeomorph.coe_refl, ← range_comp] at hi
      exact mem_iInter.1 hz i hi
  · rintro z ⟨hz, -⟩ ⟨s, rfl⟩
    exact hz (Or.inr (mem_iUnion.2 ⟨i, C.incl (A.2.arc i s),
      mem_image_of_mem _ (mem_range_self s), rfl⟩))

/-- The capped surface of a system is connected. -/
theorem connectedSpace_capped : ConnectedSpace C.Surface := by
  obtain ⟨S, hS, hSd, -⟩ := exists_dense_isPreconnected A C
  exact connectedSpace_iff_univ.2 ⟨⟨C.incl H.puncture, trivial⟩,
    hSd.closure_eq ▸ hS.closure⟩

/-- No loop of an arc separates the capped surface. -/
theorem isPreconnected_compl_capped_arc (i : Fin (2 * k)) :
    IsPreconnected (range fun s => C.incl (A.2.arc i s))ᶜ := by
  obtain ⟨S, hS, hSd, hSi⟩ := exists_dense_isPreconnected A C
  exact hS.subset_closure (hSi i).subset_compl_right fun z _ => hSd z

/-- **The genus of the capped surface.**  Its genus and the number of circles together are at
most the genus of the surface. -/
theorem genus_capped_le {h : ℕ} (hC : Surface.IsOfType C.Surface h 0 0) : h ≤ k := by
  classical
  have := C.compactSpace
  have := connectedSpace_capped A C
  have : Nonempty H.Surface := ⟨H.puncture⟩
  obtain ⟨e⟩ := H.genus_spec
  have hH : Surface.IsOfType H.Surface (k + H.alphaCount) 0 0 :=
    (Manifold3.isOfType_frontier_handlebody _).of_homeomorph e.symm
  -- cut curves of the capped surface
  obtain ⟨d⟩ := hC.nonempty_homeomorph_standardCollar
  obtain ⟨v⟩ := Canon.StandardSurface.nonempty_cutVertex h
  set a₀ : Fin h → Set C.Surface := fun i => d '' (v.curve i).range
  have ha₀ : ∀ i, Surface.IsSimpleClosedCurve (a₀ i) := fun i =>
    (v.curve i).isSimpleClosedCurve_range.image d.isEmbedding
  have hU : IsConnected (⋃ i, a₀ i)ᶜ := by
    rw [← image_iUnion, ← image_compl_eq d.bijective]
    exact v.isCutSystem.2.image d d.continuous.continuousOn
  have hUo : IsOpen (⋃ i, a₀ i)ᶜ := (isClosed_iUnion_of_finite fun i => by
    obtain ⟨η, hη, hηr⟩ := ha₀ i
    exact hηr ▸ (isCompact_range hη.continuous).isClosed).isOpen_compl
  -- moved off the centres
  have hinf : (⋃ i, a₀ i)ᶜ.Infinite := fun hfin => by
    obtain ⟨z, hz, hz'⟩ :=
      (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) hfin).inter_open_nonempty _ hUo hU.nonempty
    exact hz' hz
  let y : Fin H.alphaCount × Bool ↪ C.Surface :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans
      ((hinf.natEmbedding).trans (Embedding.subtype _)))
  have hy : ∀ p, y p ∈ (⋃ i, a₀ i)ᶜ := fun p => ((hinf.natEmbedding) _).2
  obtain ⟨φ, hφ, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓘(ℝ, ℂ))
    (by simp [Complex.finrank_real_complex]) (fun _ => BoundarylessManifold.isInteriorPoint)
    y.injective C.centre_injective
  set a : Fin h → Set C.Surface := fun i => φ '' a₀ i
  have ha : ∀ i, Disjoint (a i) (range C.centre) := fun i => disjoint_right.2 <| by
    rintro _ ⟨p, rfl⟩ ⟨z, hz, hzp⟩
    rw [← hφ p] at hzp
    exact hy p (mem_iUnion.2 ⟨i, φ.injective hzp ▸ hz⟩)
  -- pulled back, with the circles
  have hcc : ∀ i, ContinuousOn (capBack C) (a i) := fun i z hz =>
    (contMDiffAt_capBack C (disjoint_left.1 (ha i) hz)).continuousAt.continuousWithinAt
  have hinj : InjOn (capBack C) (range C.centre)ᶜ := fun z hz w hw hzw => by
    rw [← (capBack_spec C hz).2, ← (capBack_spec C hw).2, hzw]
  let b : Fin (H.alphaCount + h) → Set H.Surface :=
    Fin.append (fun l => range (A.2.alpha l)) fun i => capBack C '' a i
  have hb : ∀ i, Surface.IsSimpleClosedCurve (b i) := by
    intro i
    induction i using Fin.addCases with
    | left l =>
      exact ⟨A.2.alpha l, (A.2.circle_spec.1 l).1.isEmbedding, by simp [b]⟩
    | right i =>
      obtain ⟨η, hη, hηr⟩ := (ha₀ i).image φ.toHomeomorph.isEmbedding
      have hηa : range η = a i := hηr
      refine ⟨capBack C ∘ η, (Continuous.isClosedEmbedding
        ((hcc i).comp_continuous hη.continuous fun s => hηa ▸ mem_range_self s)
        fun s t hst => hη.injective (hinj
          (disjoint_left.1 (ha i) (hηa ▸ mem_range_self s))
          (disjoint_left.1 (ha i) (hηa ▸ mem_range_self t)) hst)).isEmbedding, ?_⟩
      simp [b, range_comp, hηa]
  have hcross : ∀ l i, Disjoint (range (A.2.alpha l)) (capBack C '' a i) := fun l i =>
    disjoint_right.2 <| by
      rintro _ ⟨z, hz, rfl⟩ hl
      exact (capBack_spec C (disjoint_left.1 (ha i) hz)).1 (mem_iUnion.2 ⟨l, hl⟩)
  have hbd : Pairwise (Disjoint on b) := by
    intro i j hij
    simp only [onFun]
    induction i using Fin.addCases with
    | left l =>
      induction j using Fin.addCases with
      | left l' => simpa [b] using A.2.circle_spec.2 fun e => hij (by rw [e])
      | right j => simpa [b] using hcross l j
    | right i =>
      induction j using Fin.addCases with
      | left l => simpa [b] using (hcross l i).symm
      | right j =>
        simp only [b, Fin.append_right]
        have hd : Disjoint (a i) (a j) :=
          (disjoint_image_iff φ.injective).2 ((disjoint_image_iff d.injective).2
            (v.isCutSystem.1 fun e => hij (by rw [e])))
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
        exact disjoint_left.1 hd hz (hinj (disjoint_left.1 (ha j) hw)
          (disjoint_left.1 (ha i) hz) hwz ▸ hw)
  have hbc : IsConnected (⋃ i, b i)ᶜ := by
    have hbU : (⋃ i, b i) =
        (⋃ l, range (A.2.alpha l)) ∪ capBack C '' ⋃ i, a i := by
      ext x
      simp only [b, mem_union, mem_iUnion, image_iUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi⟩
        induction i using Fin.addCases with
        | left l => exact Or.inl ⟨l, by simpa using hi⟩
        | right i => exact Or.inr ⟨i, by simpa using hi⟩
      · rintro (⟨l, hl⟩ | ⟨i, hi⟩)
        exacts [⟨Fin.castAdd h l, by simpa using hl⟩, ⟨Fin.natAdd _ i, by simpa using hi⟩]
    have hW : IsConnected ((⋃ i, a i)ᶜ \ range C.centre) := by
      have hWo : IsOpen (⋃ i, a i)ᶜ := by
        rw [← image_iUnion, ← image_compl_eq (f := ⇑φ) φ.bijective]
        exact φ.toHomeomorph.isOpenMap _ hUo
      have hWc : IsConnected (⋃ i, a i)ᶜ := by
        rw [← image_iUnion, ← image_compl_eq (f := ⇑φ) φ.bijective]
        exact hU.image φ φ.continuous.continuousOn
      refine ⟨?_, Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hWo hWc.isPreconnected
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range C.centre)⟩
      obtain ⟨z, hz, hz'⟩ := (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ)
        (finite_range C.centre)).inter_open_nonempty _ hWo hWc.nonempty
      exact ⟨z, hz, hz'⟩
    convert hW.image (capBack C) fun z hz =>
      (contMDiffAt_capBack C hz.2).continuousAt.continuousWithinAt using 1
    rw [hbU]
    refine Subset.antisymm (fun x hx => ?_) ?_
    · have hxγ : x ∉ ⋃ l, range (A.2.alpha l) := fun h => hx (Or.inl h)
      exact ⟨C.incl x, ⟨fun hz => hx (Or.inr ⟨_, hz, capBack_incl C hxγ⟩),
        incl_notMem_centres C hxγ⟩, capBack_incl C hxγ⟩
    · rintro _ ⟨z, ⟨hz, hzQ⟩, rfl⟩ (h | ⟨w, hw, hwz⟩)
      · exact (capBack_spec C hzQ).1 h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
        exact hz (hinj (disjoint_left.1 (ha i) hi) hzQ hwz ▸ hw)
  have := hH.card_le_of_isConnected_compl hb hbd hbc
  omega

/-- **The capped surface of a system over a circle of genus one is a torus.** -/
theorem nonempty_diffeomorph_torus {Z : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram Z}
    (A : AlphaSystem H) (C : Capping A.2.alpha) :
    Nonempty (C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)) := by
  have := C.compactSpace
  have := connectedSpace_capped A C
  have : Nonempty H.Surface := ⟨H.puncture⟩
  obtain ⟨h, hh⟩ := C.exists_isOfType
  have hne : h ≠ 0 := by
    rintro rfl
    obtain ⟨e⟩ := hh.nonempty_homeomorph_sphere
    have hS : ∀ x : C.Surface, chartAt ℂ x x ∈ StableMappingClass.Moduli.planeCoords.source :=
      fun _ => mem_univ _
    let ι : C.Surface ≃ₜ
        Manifold.ModelChange StableMappingClass.Moduli.planeCoords C.Surface hS :=
      Manifold.ModelChange.homeomorph _ _ hS
    let γ := fun s => ι (C.incl (A.2.arc 0 s))
    have hγ : Topology.IsEmbedding γ := ι.isEmbedding.comp (isEmbedding_capped_arc A C 0)
    have hrange : univ \ range γ = ι '' (range fun s => C.incl (A.2.arc 0 s))ᶜ := by
      rw [image_compl_eq ι.bijective, ← range_comp, ← compl_eq_univ_sdiff]; rfl
    refine Surface.not_isPreconnected_diff_of_planar isOpen_univ
      (φ := fun z => (e (ι.symm z) : EuclideanSpace ℝ (Fin 3)))
      (continuous_subtype_val.comp (e.continuous.comp ι.symm.continuous)).continuousOn
      (fun z _ w _ h => ι.symm.injective (e.injective (Subtype.ext h)))
      (fun z _ => (e (ι.symm z)).2) hγ.continuous hγ.injective (subset_univ _) ?_ ?_
    · rw [hrange]
      exact (Manifold.dense_compl_range_of_isEmbedding
        (isEmbedding_capped_arc A C 0)).nonempty.image ι
    · rw [hrange]
      exact (isPreconnected_compl_capped_arc A C 0).image ι ι.continuous.continuousOn
  obtain rfl : h = 1 := le_antisymm (genus_capped_le A C hh) (Nat.pos_of_ne_zero hne)
  obtain ⟨o⟩ := C.exists_orientation
  exact Surface.exists_diffeomorph_torus_of_isOfType o hh

end FloerTheory.BorderedUniqueness.Baer

end FurtherProofs.ImmersedCurves
