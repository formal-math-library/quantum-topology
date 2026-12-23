/-
Volumes and integrals under identifications of Riemannian manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Volumes under identifications

An identification of open sets of two Riemannian manifolds preserves the volume, also if the
manifolds have different model spaces, as a cylinder `ℝ × N` and a manifold with an end.  So
integrals and Lebesgue spaces are carried along.

## Main results

* `FurtherProofs.InstantonKnot.frameVolume_transContinuousLinearEquiv`: another model space does
  not change the volume.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.map_restrict`: the volumes agree.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.memLp_indicator_comp`: functions in
  Lebesgue spaces.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.carryLp`: the map of the spaces of
  square integrable functions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  (φ : E' ≃L[ℝ] E)

/-- Changes of coordinates in another model space. -/
theorem tangentCoordChange_transContinuousLinearEquiv [IsManifold I' ∞ N] (x y z : N) (v : E') :
    tangentCoordChange (I'.transContinuousLinearEquiv φ) x y z (φ v) =
      φ (tangentCoordChange I' x y z v) := by
  have hu := I'.uniqueDiffOn _ (mem_range_self (f := I') (chartAt H' x z))
  have hr : range (I'.transContinuousLinearEquiv φ) = φ.symm ⁻¹' range I' := by
    rw [I'.transContinuousLinearEquiv_range, φ.image_eq_preimage_symm]
  have hu' := (I'.transContinuousLinearEquiv φ).uniqueDiffOn _
    (mem_range_self (f := I'.transContinuousLinearEquiv φ) (chartAt H' x z))
  rw [hr] at hu'
  have h1 := φ.symm.comp_right_fderivWithin (f := φ ∘ extChartAt I' y ∘ (extChartAt I' x).symm) hu'
  have h2 := φ.comp_fderivWithin (f := extChartAt I' y ∘ (extChartAt I' x).symm) hu
  have h3 : φ.symm (I'.transContinuousLinearEquiv φ (chartAt H' x z)) = I' (chartAt H' x z) :=
    φ.symm_apply_apply _
  rw [h3, h2] at h1
  rw [tangentCoordChange_def, hr]
  exact (congrArg (fun L : E →L[ℝ] E => L (φ v)) h1).trans
    (congrArg (fun w => φ (tangentCoordChange I' x y z w)) (φ.symm_apply_apply v))

/-- The differential of the identity to the manifold with another model space. -/
theorem mfderiv_id_transContinuousLinearEquiv [IsManifold I' ∞ N] (x : N) (v : TangentSpace I' x) :
    mfderiv I' (I'.transContinuousLinearEquiv φ) (id : N → N) x v = φ v := by
  have h1 : ContMDiff I' (I'.transContinuousLinearEquiv φ) 1 (id : N → N) :=
    φ.contMDiff_transContinuousLinearEquiv_right.2 contMDiff_id
  have hx : extChartAt I' x x ∈ range I' := mem_range_self _
  have h2 : writtenInExtChartAt I' (I'.transContinuousLinearEquiv φ) x (id : N → N) =ᶠ[
      𝓝[range I'] (extChartAt I' x x)] φ := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
    exact congrArg φ ((extChartAt I' x).right_inv hy)
  have h3 : fderivWithin ℝ (writtenInExtChartAt I' (I'.transContinuousLinearEquiv φ) x id)
      (range I') (extChartAt I' x x) = φ :=
    (h2.fderivWithin_eq_of_mem hx).trans (φ.fderivWithin (I'.uniqueDiffOn _ hx))
  exact congrArg (fun L : E' →L[ℝ] E => L v)
    ((h1.mdifferentiableAt one_ne_zero).mfderiv.trans h3)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold I' ∞ N]
  [MeasurableSpace N] [BorelSpace N] {ι : Type*} [Fintype ι]

/-- The volume of a frame in another model space. -/
theorem chartVolume_transContinuousLinearEquiv (e : ι → (x : N) → TangentSpace I' x) (c : N) :
    chartVolume (I := I'.transContinuousLinearEquiv φ)
      (fun i x => mfderiv I' (I'.transContinuousLinearEquiv φ) id x (e i x)) c =
        chartVolume e c := by
  have := φ.isAddHaarMeasure_map (finBasis ℝ E').addHaar
  set k := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar
    (Measure.map φ (finBasis ℝ E').addHaar)
  have hk : (k : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hμ : (finBasis ℝ E).addHaar = (k : ℝ≥0∞) • Measure.map φ (finBasis ℝ E').addHaar :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let ψ : E' ≃ᵐ E := φ.toHomeomorph.toMeasurableEquiv
  ext s hs
  rw [chartVolume_apply _ c hs, chartVolume_apply _ c hs]
  set t := (extChartAt I' c).target ∩ (extChartAt I' c).symm ⁻¹' s
  have ht : (extChartAt (I'.transContinuousLinearEquiv φ) c).target ∩
      (extChartAt (I'.transContinuousLinearEquiv φ) c).symm ⁻¹' s = ψ.symm ⁻¹' t := by
    rw [I'.extChartAt_transContinuousLinearEquiv_target]
    rfl
  have hd (z : E') : chartDensity (I := I'.transContinuousLinearEquiv φ)
      (fun i x => mfderiv I' (I'.transContinuousLinearEquiv φ) id x (e i x)) c (ψ z) =
        (k : ℝ≥0∞)⁻¹ * chartDensity e c z := by
    have h1 : (extChartAt (I'.transContinuousLinearEquiv φ) c).symm (ψ z) =
        (extChartAt I' c).symm z := congrArg (extChartAt I' c).symm (φ.symm_apply_apply z)
    have h2 : (fun i => tangentCoordChange (I'.transContinuousLinearEquiv φ)
        ((extChartAt I' c).symm z) c ((extChartAt I' c).symm z)
        (mfderiv I' (I'.transContinuousLinearEquiv φ) id ((extChartAt I' c).symm z)
          (e i ((extChartAt I' c).symm z)))) = φ ∘ fun i =>
            tangentCoordChange I' ((extChartAt I' c).symm z) c ((extChartAt I' c).symm z)
              (e i ((extChartAt I' c).symm z)) := by
      funext i
      rw [mfderiv_id_transContinuousLinearEquiv]
      exact tangentCoordChange_transContinuousLinearEquiv φ _ _ _ _
    have h3 (v : ι → E') : (finBasis ℝ E).addHaar (parallelepiped (φ ∘ v)) =
        k * (finBasis ℝ E').addHaar (parallelepiped v) := by
      have h4 := image_parallelepiped φ.toLinearEquiv.toLinearMap v
      have h5 : Measure.map φ (finBasis ℝ E').addHaar (parallelepiped (φ ∘ v)) =
          (finBasis ℝ E').addHaar (parallelepiped v) := by
        refine (ψ.map_apply _).trans (congrArg _ ?_)
        exact (congrArg (φ ⁻¹' ·) h4.symm).trans (preimage_image_eq _ φ.injective)
      rw [hμ, Measure.smul_apply, h5, smul_eq_mul]
    unfold chartDensity
    rw [h1, h2, h3, ENNReal.mul_inv (.inl hk) (.inl ENNReal.coe_ne_top)]
  rw [ht, hμ, Measure.restrict_smul, lintegral_smul_measure]
  have h3 : (Measure.map φ (finBasis ℝ E').addHaar).restrict (ψ.symm ⁻¹' t) =
      Measure.map ψ ((finBasis ℝ E').addHaar.restrict t) := by
    refine (ψ.restrict_map (finBasis ℝ E').addHaar (ψ.symm ⁻¹' t)).trans ?_
    rw [← preimage_comp, ψ.symm_comp_self, preimage_id]
  rw [h3, lintegral_map_equiv]
  simp only [hd]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hk), smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hk ENNReal.coe_ne_top, one_mul]

/-- **Another model space does not change the volume.** -/
theorem frameVolume_transContinuousLinearEquiv (e : ι → (x : N) → TangentSpace I' x) :
    frameVolume (I := I'.transContinuousLinearEquiv φ)
      (fun i x => mfderiv I' (I'.transContinuousLinearEquiv φ) id x (e i x)) = frameVolume e :=
  iSup_congr fun c => chartVolume_transContinuousLinearEquiv φ e c

end Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

namespace MetricFrame.IsIdentification

/-- **The volumes agree.** -/
theorem map_restrict (h : T'.IsIdentification T j) :
    (T'.volume.restrict j.source).map j = T.volume.restrict j.target := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨x⟩⟩
  · have h1 : j.target = ∅ := eq_empty_of_forall_notMem fun y _ => hN.elim (j.symm y)
    rw [h1, eq_empty_of_isEmpty j.source, Measure.restrict_empty, Measure.restrict_empty,
      Measure.map_zero]
  have h0 : finrank ℝ E' = n := by
    let b : Basis (Fin n) ℝ E' := (T'.isLocalFrameOn _).toBasisAt (T'.mem_source_index x)
    simpa using finrank_eq_card_basis b
  have h1 : finrank ℝ E = n := by
    let b : Basis (Fin n) ℝ E := (T.isLocalFrameOn _).toBasisAt (T.mem_source_index (j x))
    simpa using finrank_eq_card_basis b
  have φ : E' ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (h0.trans h1.symm)
  have hb : BoundarylessManifold (I'.transContinuousLinearEquiv φ) N := ⟨fun y => by
    have hy : φ (extChartAt I' y y) ∈ φ.toHomeomorph '' interior (range I') :=
      mem_image_of_mem φ (BoundarylessManifold.isInteriorPoint' y)
    rw [φ.toHomeomorph.image_interior] at hy
    show φ (extChartAt I' y y) ∈ interior (range (I'.transContinuousLinearEquiv φ))
    rw [I'.transContinuousLinearEquiv_range]
    exact hy⟩
  have hj : IsFrameIdentification
      (fun i x => mfderiv I' (I'.transContinuousLinearEquiv φ) id x (T'.frame i x)) T.frame j := by
    refine ⟨φ.contMDiffOn_transContinuousLinearEquiv_left.2 h.contMDiffOn,
      φ.contMDiffOn_transContinuousLinearEquiv_right.2 h.contMDiffOn_symm, fun y hy i => ?_⟩
    have h2 := mfderiv_comp (I' := I'.transContinuousLinearEquiv φ) (g := j) (f := (id : N → N)) y
      ((φ.contMDiffAt_transContinuousLinearEquiv_left.2 (h.contMDiffAt hy)).mdifferentiableAt
        (by simp))
      ((φ.contMDiff_transContinuousLinearEquiv_right.2 contMDiff_id).mdifferentiableAt
        (n := 1) one_ne_zero)
    exact (congrArg (fun L : TangentSpace I' y →L[ℝ] TangentSpace I (j y) => L (T'.frame i y))
      h2).symm.trans (h.mfderiv_frame i y hy)
  have h2 := hj.map_restrict
  rwa [frameVolume_transContinuousLinearEquiv] at h2

variable {W : Type*}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] in
theorem aemeasurable (h : T'.IsIdentification T j) :
    AEMeasurable j (T'.volume.restrict j.source) :=
  h.contMDiffOn.continuousOn.aemeasurable j.open_source.measurableSet

/-- What holds almost everywhere on `M` holds almost everywhere on the source. -/
theorem ae_comp (h : T'.IsIdentification T j) {p : M → Prop} (hp : ∀ᵐ y ∂T.volume, p y) :
    ∀ᵐ x ∂T'.volume, x ∈ j.source → p (j x) := by
  have h' : ∀ᵐ y ∂(T'.volume.restrict j.source).map j, p y := by
    rw [h.map_restrict]
    exact ae_restrict_of_ae hp
  exact (ae_restrict_iff' j.open_source.measurableSet).1 (ae_of_ae_map h.aemeasurable h')

/-- The integral over the source of a function carried along. -/
theorem lintegral_comp (h : T'.IsIdentification T j) {f : M → ℝ≥0∞} (hf : AEMeasurable f T.volume) :
    ∫⁻ x in j.source, f (j x) ∂T'.volume = ∫⁻ y in j.target, f y ∂T.volume := by
  rw [← h.map_restrict, lintegral_map' (by rw [h.map_restrict]; exact hf.restrict) h.aemeasurable]

variable [NormedAddCommGroup W] {p : ℝ≥0∞} {f : M → W}

/-- The integral over the source of a function carried along. -/
theorem integral_comp [NormedSpace ℝ W] (h : T'.IsIdentification T j)
    (hf : AEStronglyMeasurable f T.volume) :
    ∫ x in j.source, f (j x) ∂T'.volume = ∫ y in j.target, f y ∂T.volume := by
  rw [← h.map_restrict, integral_map h.aemeasurable (by rw [h.map_restrict]; exact hf.restrict)]

/-- Lebesgue norms of functions carried to the source and extended by zero. -/
theorem eLpNorm_indicator_comp (h : T'.IsIdentification T j)
    (hf : AEStronglyMeasurable f T.volume) :
    eLpNorm (j.source.indicator (f ∘ j)) p T'.volume =
      eLpNorm (j.target.indicator f) p T.volume := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict j.open_source.measurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict j.open_target.measurableSet, ← h.map_restrict,
    eLpNorm_map_measure (by rw [h.map_restrict]; exact hf.restrict) h.aemeasurable]

/-- Functions in a Lebesgue space carried to the source and extended by zero. -/
theorem memLp_indicator_comp (h : T'.IsIdentification T j) (hf : MemLp f p T.volume) :
    MemLp (j.source.indicator (f ∘ j)) p T'.volume := by
  have hr : MemLp f p ((T'.volume.restrict j.source).map j) := by
    rw [h.map_restrict]
    exact hf.restrict _
  exact (memLp_indicator_iff_restrict j.open_source.measurableSet).2 (hr.comp_of_map h.aemeasurable)

private theorem norm_toLp_indicator_comp_le (h : T'.IsIdentification T j) (f : Lp W 2 T.volume) :
    ‖(h.memLp_indicator_comp (Lp.memLp f)).toLp‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, Lp.norm_toLp, Lp.norm_def, h.eLpNorm_indicator_comp (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f)

variable [NormedSpace ℝ W]

variable (W) in
/-- **Square integrable functions carried to the source** and extended by zero. -/
def carryLp (h : T'.IsIdentification T j) : Lp W 2 T.volume →L[ℝ] Lp W 2 T'.volume :=
  LinearMap.mkContinuous
    { toFun f := (h.memLp_indicator_comp (Lp.memLp f)).toLp
      map_add' f g := by
        refine (MemLp.toLp_congr _ ((h.memLp_indicator_comp (Lp.memLp f)).add
          (h.memLp_indicator_comp (Lp.memLp g))) ?_).trans (MemLp.toLp_add _ _)
        filter_upwards [h.ae_comp (Lp.coeFn_add f g)] with x hx
        by_cases hxj : x ∈ j.source
        · rw [Pi.add_apply, indicator_of_mem hxj, indicator_of_mem hxj, indicator_of_mem hxj]
          exact hx hxj
        · simp [hxj]
      map_smul' c f := by
        refine (MemLp.toLp_congr _ ((h.memLp_indicator_comp (Lp.memLp f)).const_smul c) ?_).trans
          (MemLp.toLp_const_smul _ _)
        filter_upwards [h.ae_comp (Lp.coeFn_smul c f)] with x hx
        by_cases hxj : x ∈ j.source
        · rw [Pi.smul_apply, indicator_of_mem hxj, indicator_of_mem hxj]
          exact hx hxj
        · simp [hxj] }
    1 h.norm_toLp_indicator_comp_le

theorem coeFn_carryLp (h : T'.IsIdentification T j) (f : Lp W 2 T.volume) :
    h.carryLp W f =ᵐ[T'.volume] j.source.indicator (f ∘ j) :=
  (h.memLp_indicator_comp (Lp.memLp f)).coeFn_toLp

theorem norm_carryLp_le (h : T'.IsIdentification T j) (f : Lp W 2 T.volume) :
    ‖h.carryLp W f‖ ≤ ‖f‖ :=
  (h.norm_toLp_indicator_comp_le f).trans_eq (one_mul _)

end MetricFrame.IsIdentification

end FurtherProofs.InstantonKnot
