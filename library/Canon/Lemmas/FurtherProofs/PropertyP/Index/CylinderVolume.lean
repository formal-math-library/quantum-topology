/-
The volume of a cylinder over a three-manifold.
-/
import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.FrameVolumeModel

/-!
# The volume of a cylinder

Let an open part of a four-manifold have the coordinates `(t, y)` with a time `t` and a point `y` of
a closed three-manifold, such that the frame of the cylinder goes to the frame of the manifold up
to matrices of determinant one in absolute value.  Then the volume of the manifold is the product of
Lebesgue measure with the volume of the three-manifold.

## Main results

* `FurtherProofs.PropertyP.frameVolume_image_cylinder`: the volume of an image.
* `FurtherProofs.PropertyP.map_restrict_cylinder`: the measures.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Module
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Box

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A parallelepiped in a product with the line. -/
theorem parallelepiped_cons (u : Fin 3 → E') :
    parallelepiped (Fin.cons (1, 0) fun i => (0, u i) : Fin 4 → ℝ × E') =
      Icc 0 1 ×ˢ parallelepiped u := by
  ext ⟨t, v⟩
  simp only [mem_parallelepiped_iff, mem_prod, InstantonFloer.sum_smul_cons u, Prod.ext_iff]
  constructor
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ⟨⟨hc.1 0, hc.2 0⟩, fun i => c i.succ, ⟨fun i => hc.1 i.succ, fun i => hc.2 i.succ⟩, rfl⟩
  · rintro ⟨ht, c, hc, rfl⟩
    exact ⟨Fin.cons t c, ⟨fun i => Fin.cases ht.1 hc.1 i, fun i => Fin.cases ht.2 hc.2 i⟩, rfl, rfl⟩

/-- Its volume. -/
theorem prod_parallelepiped_cons [MeasurableSpace E'] [BorelSpace E'] (μ : Measure E') [SFinite μ]
    (u : Fin 3 → E') : (volume.prod μ)
      (parallelepiped (Fin.cons (1, 0) fun i => (0, u i) : Fin 4 → ℝ × E')) =
      μ (parallelepiped u) := by
  rw [parallelepiped_cons, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    one_mul]

end Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}

omit [IsManifold J ∞ N] [FiniteDimensional ℝ E'] [BoundarylessManifold J N] in
/-- Parts of a cylinder over a chart in coordinates. -/
theorem measurableSet_cylinder_chart (y₀ : N) {s : Set (ℝ × N)} (hs : MeasurableSet s) :
    MeasurableSet {p : ℝ × E' | p.2 ∈ (extChartAt J y₀).target ∧
      (p.1, (extChartAt J y₀).symm p.2) ∈ s} := by
  have hT := measurableSet_extChartAt_target J y₀
  have hc : ContinuousOn (fun p : ℝ × E' => (p.1, (extChartAt J y₀).symm p.2))
      (univ ×ˢ (extChartAt J y₀).target) := continuousOn_fst.prodMk
    ((continuousOn_extChartAt_symm y₀).comp continuousOn_snd fun p hp => hp.2)
  have h' := (MeasurableSet.univ.prod hT).subtype_image (hc.domRestrict.measurable hs)
  convert h' using 1
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p, mem_univ _, h1⟩, h2, rfl⟩
  · rintro ⟨⟨q, hq⟩, hqs, rfl⟩
    exact ⟨hq.2, hqs⟩

/-- An integral over a part of a cylinder over a chart. -/
theorem lintegral_chartDensity_prod (hf : IsLocalFrameOn J E' ∞ f univ) (y₀ : N) {s : Set (ℝ × N)}
    (hs : MeasurableSet s) (hsub : s ⊆ univ ×ˢ (chartAt H' y₀).source) [SFinite (frameVolume f)] :
    ∫⁻ p in {p | p.2 ∈ (extChartAt J y₀).target ∧ (p.1, (extChartAt J y₀).symm p.2) ∈ s},
      chartDensity f y₀ p.2 ∂volume.prod (finBasis ℝ E').addHaar =
      (volume.prod (frameVolume f)) s := by
  have hS := measurableSet_cylinder_chart (J := J) y₀ hs
  set S := {p : ℝ × E' | p.2 ∈ (extChartAt J y₀).target ∧ (p.1, (extChartAt J y₀).symm p.2) ∈ s}
  set μ := (finBasis ℝ E').addHaar
  have hT := measurableSet_extChartAt_target J y₀
  have hdens : AEMeasurable (chartDensity f y₀) (μ.restrict (extChartAt J y₀).target) := by
    have hc : ContinuousOn (chartDensity f y₀) (extChartAt J y₀).target := by
      have h := ENNReal.continuous_ofReal.comp_continuousOn
        (contDiffOn_toReal_chartDensity hf y₀).continuousOn
      refine h.congr fun y hy => ?_
      exact (ENNReal.ofReal_toReal (chartDensity_ne_top hf y₀ hy)).symm
    exact hc.aemeasurable hT
  have hdens' : AEMeasurable (fun p : ℝ × E' => chartDensity f y₀ p.2)
      ((volume.prod μ).restrict S) := by
    have h1 : AEMeasurable (fun p : ℝ × E' => chartDensity f y₀ p.2)
        ((volume : Measure ℝ).prod (μ.restrict (extChartAt J y₀).target)) :=
      hdens.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : (volume.prod μ).restrict S ≤
        (volume : Measure ℝ).prod (μ.restrict (extChartAt J y₀).target) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
        Measure.restrict_univ]
      exact Measure.restrict_mono_set _ fun p hp => ⟨mem_univ _, hp.1⟩
    exact h1.mono_measure h2
  rw [← lintegral_indicator hS, lintegral_prod _ ((aemeasurable_indicator_iff hS).2 hdens'),
    Measure.prod_apply hs]
  refine lintegral_congr fun t => ?_
  have hst : MeasurableSet (Prod.mk t ⁻¹' s) := measurable_prodMk_left hs
  rw [frameVolume_apply_of_subset f y₀ hst fun y hy => (hsub hy).2, chartVolume_apply f y₀ hst,
    ← lintegral_indicator (measurableSet_extChartAt_target_inter_preimage y₀ hst)]
  rfl

/-- **The volume of the image of a small part of a cylinder** under a map which carries its frame
to a family of fields. -/
theorem frameVolume_image_cylinder_of_subset_chart (hf : IsLocalFrameOn J E' ∞ f univ)
    [SFinite (frameVolume f)] (L : E ≃L[ℝ] ℝ × E') (he : ∀ x, LinearIndependent ℝ fun i => e i x)
    {Φ : ℝ × N → M} {s : Set (ℝ × N)} (hs : MeasurableSet s) (hΦs : MeasurableSet (Φ '' s))
    (hinj : InjOn Φ s) (hΦ : ∀ p ∈ s, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I Φ p)
    (hd : ∀ p ∈ s, ∀ i, mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p) = e i (Φ p))
    (y₀ : N) (x₀ : M) (hy₀ : s ⊆ univ ×ˢ (chartAt H' y₀).source)
    (hx₀ : Φ '' s ⊆ (chartAt H x₀).source) :
    frameVolume e (Φ '' s) = (volume.prod (frameVolume f)) s := by
  rw [← lintegral_chartDensity_prod hf y₀ hs hy₀]
  have hS := measurableSet_cylinder_chart (J := J) y₀ hs
  set c := extChartAt J y₀
  set S := {p : ℝ × E' | p.2 ∈ c.target ∧ (p.1, c.symm p.2) ∈ s}
  have hopen := isOpen_extChartAt_target_of_boundaryless (I := J) y₀
  set κ : E → ℝ × N := fun z => ((L z).1, c.symm (L z).2)
  have hκs : κ '' (L ⁻¹' S) = s := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hp
      have h1 : p.2 ∈ c.source := by
        rw [extChartAt_source]
        exact (hy₀ hp).2
      refine ⟨L.symm (p.1, c p.2), ⟨?_, ?_⟩, ?_⟩
      · rw [L.apply_symm_apply]
        exact c.map_source h1
      · rw [L.apply_symm_apply]
        simpa [c.left_inv h1] using hp
      · simp [κ, c.left_inv h1]
  have himg : (Φ ∘ κ) '' (L ⁻¹' S) = Φ '' s := by rw [image_comp, hκs]
  -- the derivative of the chart
  have hdiff : ∀ w ∈ c.target, MDifferentiableAt 𝓘(ℝ, E') J c.symm w := fun w hw =>
    ((contMDiffOn_extChartAt_symm (n := 1) y₀).contMDiffAt
      (hopen.mem_nhds hw)).mdifferentiableAt one_ne_zero
  have hDT : ∀ w ∈ c.target, ∀ u : E', (mfderiv 𝓘(ℝ, E') J c.symm w : E' →L[ℝ] E')
      (tangentCoordChange J (c.symm w) y₀ (c.symm w) u) = u := fun w hw => by
    have hcw : c.symm w ∈ c.source := c.map_target hw
    set T := tangentCoordChange J (c.symm w) y₀ (c.symm w)
    set D : E' →L[ℝ] E' := mfderiv 𝓘(ℝ, E') J c.symm w
    have hTD : T.comp D = ContinuousLinearMap.id ℝ E' := by
      have h1 : HasFDerivAt (c ∘ c.symm) (T.comp D) w :=
        hasFDerivAt_extChartAt_comp J (hdiff w hw) hcw
      have h2 : c ∘ c.symm =ᶠ[𝓝 w] fun w => w := by
        filter_upwards [hopen.mem_nhds hw] with w' hw'
        exact c.right_inv hw'
      exact h1.unique ((hasFDerivAt_id (𝕜 := ℝ) w).congr_of_eventuallyEq h2)
    have hT : Function.LeftInverse (tangentCoordChange J y₀ (c.symm w) (c.symm w)) T := fun u =>
      (tangentCoordChange_comp ⟨⟨mem_extChartAt_source (c.symm w), hcw⟩,
        mem_extChartAt_source (c.symm w)⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source (c.symm w)))
    exact fun u => hT.injective (congrArg (fun B : E' →L[ℝ] E' => B (T u)) hTD)
  have hκd : ∀ z ∈ L ⁻¹' S, HasMFDerivAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod J) κ z
      ((ContinuousLinearMap.fst ℝ ℝ E' ∘L (L : E →L[ℝ] ℝ × E')).prod
        ((mfderiv 𝓘(ℝ, E') J c.symm (L z).2 : E' →L[ℝ] E') ∘L ContinuousLinearMap.snd ℝ ℝ E' ∘L
          (L : E →L[ℝ] ℝ × E'))) := fun z hz =>
    HasMFDerivAt.prodMk
      (ContinuousLinearMap.fst ℝ ℝ E' ∘L (L : E →L[ℝ] ℝ × E')).hasFDerivAt.hasMFDerivAt
      ((hdiff (L z).2 hz.1).hasMFDerivAt.comp z
        (ContinuousLinearMap.snd ℝ ℝ E' ∘L (L : E →L[ℝ] ℝ × E')).hasFDerivAt.hasMFDerivAt)
  have hcomp : ∀ z ∈ L ⁻¹' S, HasMFDerivAt 𝓘(ℝ, E) I (Φ ∘ κ) z _ := fun z hz =>
    HasMFDerivAt.comp z (hΦ (κ z) hz.2).hasMFDerivAt (hκd z hz)
  -- the coordinates of the fields
  set u : E' → Fin 3 → E' := fun w i =>
    tangentCoordChange J (c.symm w) y₀ (c.symm w) (f i (c.symm w))
  set b : ℝ × E' → Fin 4 → ℝ × E' := fun p => Fin.cons (1, 0) fun i => (0, u p.2 i)
  have hcarry : ∀ z ∈ L ⁻¹' S, ∀ i,
      e i ((Φ ∘ κ) z) = mfderiv 𝓘(ℝ, E) I (Φ ∘ κ) z (L.symm (b (L z) i)) := fun z hz i => by
    rw [(hcomp z hz).mfderiv, Function.comp_apply, ← hd (κ z) hz.2 i]
    refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (κ z)) ?_
    have h1 : L (L.symm (b (L z) i)) = b (L z) i := L.apply_symm_apply _
    refine Eq.trans ?_ (congrArg (fun p : ℝ × E' =>
      ((p.1, (mfderiv 𝓘(ℝ, E') J c.symm (L z).2 : E' →L[ℝ] E') p.2) : ℝ × E')) h1).symm
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ, E') J c.symm (L z).2 : E' →L[ℝ] E')).symm
    · exact Prod.ext rfl (hDT (L z).2 hz.1 (f i (c.symm (L z).2))).symm
  have himm : ∀ z ∈ L ⁻¹' S, Function.Injective (mfderiv 𝓘(ℝ, E) I (Φ ∘ κ) z) := fun z hz => by
    set A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (Φ ∘ κ) z
    have h1 : ∀ i, A (L.symm (b (L z) i)) = e i ((Φ ∘ κ) z) := fun i => (hcarry z hz i).symm
    have h2 : LinearIndependent ℝ fun i => A (L.symm (b (L z) i)) := by
      simp only [h1]
      exact he _
    have h3 : Fintype.card (Fin 4) = finrank ℝ E := by
      rw [L.toLinearEquiv.finrank_eq]
      exact (finrank_eq_card_basis
        ((isLocalFrameOn_cylinderFrame hf).toBasisAt (mem_univ (κ z)))).symm
    refine (LinearMap.injective_iff_surjective (f := A.toLinearMap)).2 fun w => ?_
    have h4 := h2.span_eq_top_of_card_eq_finrank' h3
    have h5 : Submodule.span ℝ (range fun i => A (L.symm (b (L z) i))) ≤
        LinearMap.range A.toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩)
    exact h5 (h4 ▸ Submodule.mem_top)
  rw [← himg, frameVolume_image_eq_lintegral e x₀ (L.continuous.measurable hS) (himg ▸ hΦs) ?_
    (himg ▸ hx₀) fun z hz => (hcomp z hz).mdifferentiableAt]
  · set μ := (finBasis ℝ E).addHaar
    set μ' := (volume : Measure ℝ).prod (finBasis ℝ E').addHaar
    set ν := μ.map L
    have hL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
    have hν : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map μ
    have hbox : ∀ v : Fin 4 → ℝ × E', ν (parallelepiped v) =
        μ (parallelepiped fun i => L.symm (v i)) := fun v => by
      rw [hL.map_apply, ← L.image_symm_eq_preimage]
      exact congrArg μ (image_parallelepiped (L.symm : ℝ × E' →ₗ[ℝ] E) v)
    calc ∫⁻ z in L ⁻¹' S, ENNReal.ofReal |(fderiv ℝ (extChartAt I x₀ ∘ Φ ∘ κ) z).det| *
          chartDensity e x₀ (extChartAt I x₀ ((Φ ∘ κ) z)) ∂μ
        = ∫⁻ z in L ⁻¹' S, (ν (parallelepiped (b (L z))))⁻¹ ∂μ := by
          refine setLIntegral_congr_fun (L.continuous.measurable hS) fun z hz => ?_
          rw [hbox]
          exact abs_det_mul_chartDensity_eq e (hx₀ (mem_image_of_mem Φ hz.2))
            (hcomp z hz).mdifferentiableAt (himm z hz) _ (hcarry z hz)
      _ = ∫⁻ p in S, (ν (parallelepiped (b p)))⁻¹ ∂ν := by
          rw [hL.restrict_map, hL.lintegral_map]
      _ = ∫⁻ p in S, (μ' (parallelepiped (b p)))⁻¹ ∂μ' := by
          rw [← withDensity_apply _ hS, ← withDensity_apply _ hS]
          exact congrArg (fun m : Measure (ℝ × E') => m S)
            (withDensity_inv_parallelepiped_eq μ' ν fun i p => b p i)
      _ = ∫⁻ p in S, chartDensity f y₀ p.2 ∂μ' := by
          refine setLIntegral_congr_fun hS fun p _ => ?_
          rw [prod_parallelepiped_cons]
          rfl
  · intro z hz z' hz' h
    have h1 := hinj hz.2 hz'.2 h
    exact L.injective (Prod.ext (Prod.ext_iff.1 h1).1
      (c.symm.injOn hz.1 hz'.1 (Prod.ext_iff.1 h1).2))

variable {j : OpenPartialHomeomorph (ℝ × N) M} [CompactSpace N]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompactSpace N]
  [ChartedSpace H' N] [ChartedSpace H M] [BoundarylessManifold J N] in
/-- Images of measurable sets under a partial homeomorphism are measurable. -/
theorem measurableSet_image_openPartialHomeomorph {s : Set (ℝ × N)} (hs : MeasurableSet s)
    (hsj : s ⊆ j.source) : MeasurableSet (j '' s) := by
  rw [j.image_eq_target_inter_inv_preimage hsj]
  have h := j.continuousOn_symm.domRestrict.measurable hs
  convert j.open_target.measurableSet.subtype_image h using 1
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨⟨y, hy⟩, hys, rfl⟩
  · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
    exact ⟨hz, hzs⟩

/-- **The volume of the image of a part of a cylinder.** -/
theorem frameVolume_image_cylinder (hf : IsLocalFrameOn J E' ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) {A : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ x, |(A x).det| = 1)
    (hj : ∀ p ∈ j.source, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I j p)
    (hd : ∀ p ∈ j.source, ∀ i, mfderiv (𝓘(ℝ, ℝ).prod J) I j p (cylinderFrame f i p) =
      ∑ k, A (j p) i k • e k (j p)) {s : Set (ℝ × N)} (hs : MeasurableSet s) (hsj : s ⊆ j.source) :
    frameVolume e (j '' s) = (volume.prod (frameVolume f)) s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have : SecondCountableTopology H' := J.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H' N
  have := isLocallyFiniteMeasure_frameVolume hf
  have hli : ∀ x, LinearIndependent ℝ fun i => ∑ k, A x i k • e k x := fun x =>
    Fintype.linearIndependent_iff.2 fun g hg => congrFun
      (Matrix.eq_zero_of_vecMul_eq_zero
        (fun h0 => one_ne_zero ((hA x).symm.trans (abs_eq_zero.2 h0))) (funext fun j =>
        Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x))
          (Matrix.vecMul g (A x)) (by
            simp only [Finset.smul_sum, smul_smul] at hg
            rw [Finset.sum_comm] at hg
            simpa only [Matrix.vecMul, dotProduct, Finset.sum_smul] using hg) j))
  let b : Basis (Fin 4) ℝ E := he.toBasisAt (mem_univ (j p₀))
  let b' : Basis (Fin 4) ℝ (ℝ × E') := (isLocalFrameOn_cylinderFrame hf).toBasisAt (mem_univ p₀)
  have L : E ≃L[ℝ] ℝ × E' := (b.equiv b' (Equiv.refl _)).toContinuousLinearEquiv
  rw [← frameVolume_matrix_smul_of_abs_det_eq_one he hA]
  set e' : Fin 4 → (x : M) → TangentSpace I x := fun i x => ∑ k, A x i k • e k x
  set W : N × M → Set (ℝ × N) := fun q => (univ ×ˢ (chartAt H' q.1).source) ∩
    (j.source ∩ j ⁻¹' (chartAt H q.2).source)
  have hW : ∀ q, IsOpen (W q) := fun q => (isOpen_univ.prod (chartAt H' q.1).open_source).inter
    (j.continuousOn.isOpen_inter_preimage j.open_source (chartAt H q.2).open_source)
  obtain ⟨T, hT, hTW⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have hsub : s ⊆ ⋃ q ∈ T, W q := fun x hx => by
    rw [hTW]
    exact mem_iUnion.2 ⟨(x.2, j x), ⟨mem_univ _, mem_chart_source H' x.2⟩, hsj hx,
      mem_chart_source H (j x)⟩
  obtain ⟨q, rfl⟩ := hT.exists_eq_range <| by
    by_contra h
    simp [not_nonempty_iff_eq_empty.1 h] at hsub
    exact notMem_empty p₀ (hsub ▸ hp₀)
  set B := disjointed fun n => s ∩ W (q n)
  have hB : ∀ n, MeasurableSet (B n) :=
    MeasurableSet.disjointed fun n => hs.inter (hW (q n)).measurableSet
  have hBW : ∀ n, B n ⊆ s ∩ W (q n) := disjointed_subset _
  have hBu : ⋃ n, B n = s := by
    rw [iUnion_disjointed, ← inter_iUnion, inter_eq_left]
    simpa using hsub
  have hBj : ∀ n, B n ⊆ j.source := fun n => (hBW n).trans (inter_subset_left.trans hsj)
  rw [← hBu, image_iUnion, measure_iUnion ?_
    fun n => measurableSet_image_openPartialHomeomorph (hB n) (hBj n),
    measure_iUnion (disjoint_disjointed _) hB]
  · exact tsum_congr fun n => frameVolume_image_cylinder_of_subset_chart hf L hli (hB n)
      (measurableSet_image_openPartialHomeomorph (hB n) (hBj n)) (j.injOn.mono (hBj n))
      (fun p hp => hj p (hBj n hp)) (fun p hp => hd p (hBj n hp)) (q n).1 (q n).2
      (fun x hx => (hBW n hx).2.1) (by rintro _ ⟨x, hx, rfl⟩; exact (hBW n hx).2.2.2)
  · intro n m hnm
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact (disjoint_left.1 (disjoint_disjointed _ hnm) hx)
      (j.injOn (hBj m hy) (hBj n hx) hyx ▸ hy)

/-- **The volume of a cylinder** is the product measure. -/
theorem map_restrict_cylinder (hf : IsLocalFrameOn J E' ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) {A : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ x, |(A x).det| = 1)
    (hj : ∀ p ∈ j.source, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I j p)
    (hd : ∀ p ∈ j.source, ∀ i, mfderiv (𝓘(ℝ, ℝ).prod J) I j p (cylinderFrame f i p) =
      ∑ k, A (j p) i k • e k (j p)) :
    ((volume.prod (frameVolume f)).restrict j.source).map j =
      (frameVolume e).restrict j.target := by
  have hm : AEMeasurable j ((volume.prod (frameVolume f)).restrict j.source) :=
    j.continuousOn.aemeasurable j.open_source.measurableSet
  ext t ht
  have hmt : MeasurableSet (j.source ∩ j ⁻¹' t) := by
    have h := j.continuousOn.domRestrict.measurable ht
    convert j.open_source.measurableSet.subtype_image h using 1
    ext y
    constructor
    · rintro ⟨hy, hys⟩
      exact ⟨⟨y, hy⟩, hys, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
      exact ⟨hz, hzs⟩
  rw [Measure.map_apply_of_aemeasurable hm ht, Measure.restrict_apply ht,
    Measure.restrict_apply' j.open_source.measurableSet, inter_comm,
    ← frameVolume_image_cylinder hf he hA hj hd hmt inter_subset_left]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
    exact ⟨hxt, j.map_source hx⟩
  · rintro ⟨hyt, hy⟩
    exact ⟨j.symm y, ⟨j.map_target hy, by rwa [mem_preimage, j.right_inv hy]⟩, j.right_inv hy⟩

end FurtherProofs.PropertyP
