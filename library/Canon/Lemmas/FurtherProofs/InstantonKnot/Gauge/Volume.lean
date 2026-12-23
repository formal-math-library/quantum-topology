/-
The volume of a Riemannian manifold given by an orthonormal frame that need not be continuous.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic

/-!
# The volume of a frame which need not be continuous

The frame of a `FurtherProofs.InstantonKnot.MetricFrame` is turned against smooth local frames by
rotations, which do not change the volume of the parallelepiped that it spans.  So its volume
measure is that of each gauge: it has a smooth positive density in every chart, is finite on
compact sets and positive on open ones.

## Main definitions and results

* `FurtherProofs.InstantonKnot.MetricFrame.volume`: the volume.
* `FurtherProofs.InstantonKnot.MetricFrame.gauge`: the smooth local frames.
* `FurtherProofs.InstantonKnot.MetricFrame.frameVolume_gauge`: they have the same volume.
* `FurtherProofs.InstantonKnot.MetricFrame.contDiffOn_toReal_chartDensity`,
  `FurtherProofs.InstantonKnot.MetricFrame.toReal_chartDensity_pos`: the density in a chart.
* `FurtherProofs.InstantonKnot.MetricFrame.integral_chartVolume`: integrals in a chart.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (T : MetricFrame I M n)

/-- The smooth local frame of a gauge. -/
def gauge (k : T.Index) (i : Fin n) (x : M) : TangentSpace I x :=
  ∑ j, T.turn k x i j • T.frame j x

/-- The frame of a gauge is smooth on its set. -/
theorem isLocalFrameOn_gauge (k : T.Index) : IsLocalFrameOn I E ∞ (T.gauge k) (T.source k) :=
  T.isLocalFrameOn k

/-- At each point of its set the frame of a gauge is a basis, also when it is read in a chart. -/
theorem exists_basis_chartVectorField [BoundarylessManifold I M] (k : T.Index) (c : M) {y : E}
    (hy : y ∈ (extChartAt I c).target) (hk : (extChartAt I c).symm y ∈ T.source k) :
    ∃ B : Basis (Fin n) ℝ E, ∀ j, B j = chartVectorField (T.gauge k j) c y := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt_symm (I := I) c hy
  refine ⟨((T.isLocalFrameOn_gauge k).toBasisAt hk).map L.symm.toLinearEquiv, fun j => ?_⟩
  refine (Basis.map_apply _ _ _).trans ?_
  have h : (L.symm : TangentSpace I ((extChartAt I c).symm y) →L[ℝ] TangentSpace 𝓘(ℝ, E) y) =
      (mfderiv 𝓘(ℝ, E) I (extChartAt I c).symm y).inverse := by
    rw [← hL, ContinuousLinearMap.inverse_equiv]
  rw [IsLocalFrameOn.toBasisAt_coe]
  exact congrArg (fun A : TangentSpace I ((extChartAt I c).symm y) →L[ℝ] TangentSpace 𝓘(ℝ, E) y =>
    A (T.gauge k j ((extChartAt I c).symm y))) h

/-- The frame of a gauge read in a chart is smooth. -/
theorem contDiffAt_chartVectorField [CompleteSpace E] [BoundarylessManifold I M] (k : T.Index)
    (j : Fin n) (c : M) {y : E} (hy : y ∈ (extChartAt I c).target)
    (hk : (extChartAt I c).symm y ∈ T.source k) :
    ContDiffAt ℝ ∞ (chartVectorField (T.gauge k j) c) y :=
  contMDiffAt_vectorSpace_iff_contDiffAt.1 (ContMDiffAt.mpullback_vectorField_preimage (m := ∞)
    (n := ∞) (((T.isLocalFrameOn_gauge k).contMDiffOn j).contMDiffAt
      ((T.isOpen_source k).mem_nhds hk))
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless c).mem_nhds hy))
    (isInvertible_mfderiv_extChartAt_symm c hy) (by simp))

/-- A rotation does not change the determinant of a family of vectors. -/
theorem det_sum_turn_smul (B : Basis (Fin n) ℝ E) (k : T.Index) (x : M) (v : Fin n → E) :
    B.det (fun i => ∑ j, T.turn k x i j • v j) = B.det v := by
  have h : B.toMatrix (fun i => ∑ j, T.turn k x i j • v j) =
      B.toMatrix v * (T.turn k x).transpose := by
    ext a i
    simp [Basis.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [Basis.det_apply, Basis.det_apply, h, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2, mul_one]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Riemannian volume. -/
abbrev volume [MeasurableSpace M] [BorelSpace M] : Measure M := frameVolume T.frame

/-- In a chart the volumes of the frame and of a gauge have the same density. -/
theorem chartDensity_gauge [Nonempty M] (k : T.Index) (c : M) (y : E) :
    chartDensity (T.gauge k) c y = chartDensity T.frame c y := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let B : Basis (Fin n) ℝ E := (T.isLocalFrameOn (T.index x)).toBasisAt (T.mem_source_index x)
  have h : (fun i => tangentCoordChange I ((extChartAt I c).symm y) c ((extChartAt I c).symm y)
      (T.gauge k i ((extChartAt I c).symm y))) =
      fun i => ∑ j, T.turn k ((extChartAt I c).symm y) i j •
        tangentCoordChange I ((extChartAt I c).symm y) c ((extChartAt I c).symm y)
          (T.frame j ((extChartAt I c).symm y)) := funext fun i =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
  rw [chartDensity, chartDensity, h]
  refine congrArg Inv.inv ((addHaar_parallelepiped_eq_mul _ B _).trans
    (Eq.trans ?_ (addHaar_parallelepiped_eq_mul _ B _).symm))
  rw [det_sum_turn_smul]

/-- **The volume of the frame is that of each gauge.** -/
theorem frameVolume_gauge [MeasurableSpace M] [BorelSpace M] (k : T.Index) :
    frameVolume (T.gauge k) = T.volume :=
  iSup_congr fun c => by
    have : Nonempty M := ⟨c⟩
    exact congrArg (fun ρ => Measure.map (extChartAt I c).symm
      (((finBasis ℝ E).addHaar.restrict (extChartAt I c).target).withDensity ρ))
      (funext fun y => T.chartDensity_gauge k c y)

variable [BoundarylessManifold I M]

/-- The density of the volume in a chart is smooth. -/
theorem contDiffOn_toReal_chartDensity (c : M) :
    ContDiffOn ℝ ∞ (fun y => (chartDensity T.frame c y).toReal) (extChartAt I c).target := by
  intro y hy
  have : Nonempty M := ⟨c⟩
  set k := T.index ((extChartAt I c).symm y)
  have hk := T.mem_source_index ((extChartAt I c).symm y)
  obtain ⟨B, hB⟩ := T.exists_basis_chartVectorField k c hy hk
  refine ((contDiffAt_div_abs_basis_det (fun j => T.contDiffAt_chartVectorField k j c hy hk) B hB
    ((finBasis ℝ E).addHaar (parallelepiped B)).toReal⁻¹).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [(isOpen_extChartAt_target_of_boundaryless c).mem_nhds hy] with z hz
  rw [← T.chartDensity_gauge k, toReal_chartDensity_eq_of_basis _ c hz B]

/-- The density of the volume in a chart is positive. -/
theorem toReal_chartDensity_pos (c : M) {y : E} (hy : y ∈ (extChartAt I c).target) :
    0 < (chartDensity T.frame c y).toReal := by
  have : Nonempty M := ⟨c⟩
  obtain ⟨B, hB⟩ := T.exists_basis_chartVectorField _ c hy
    (T.mem_source_index ((extChartAt I c).symm y))
  rw [← T.chartDensity_gauge (T.index ((extChartAt I c).symm y)),
    toReal_chartDensity_eq_of_basis _ c hy B, ← funext hB, B.det_self, abs_one, div_one, inv_pos,
    ← Basis.coe_parallelepiped]
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior _ B.parallelepiped.interior_nonempty).ne'
    B.parallelepiped.isCompact.measure_lt_top.ne

/-- The density of the volume in a chart is finite. -/
theorem chartDensity_ne_top (c : M) {y : E} (hy : y ∈ (extChartAt I c).target) :
    chartDensity T.frame c y ≠ ⊤ := fun h => by
  have := T.toReal_chartDensity_pos c hy
  rw [h, ENNReal.toReal_top] at this
  exact lt_irrefl _ this

/-- The density of the volume in a chart is continuous. -/
theorem continuousOn_chartDensity (c : M) :
    ContinuousOn (chartDensity T.frame c) (extChartAt I c).target :=
  (ENNReal.continuous_ofReal.comp_continuousOn (T.contDiffOn_toReal_chartDensity c).continuousOn)
    |>.congr fun _ hy => (ENNReal.ofReal_toReal (T.chartDensity_ne_top c hy)).symm

variable [MeasurableSpace M] [BorelSpace M]

/-- The volume is finite near every point. -/
instance isLocallyFiniteMeasure_volume : IsLocallyFiniteMeasure T.volume := by
  refine ⟨fun c => ?_⟩
  have ho := isOpen_extChartAt_target_of_boundaryless (I := I) c
  have hc := mem_extChartAt_target (I := I) c
  set C := chartDensity T.frame c (extChartAt I c c) + 1
  have hO : IsOpen ((extChartAt I c).target ∩ chartDensity T.frame c ⁻¹' Iio C) :=
    (T.continuousOn_chartDensity c).isOpen_inter_preimage ho isOpen_Iio
  set W := (extChartAt I c).source ∩ extChartAt I c ⁻¹'
    (((extChartAt I c).target ∩ chartDensity T.frame c ⁻¹' Iio C) ∩
      Metric.ball (extChartAt I c c) 1)
  have hW : IsOpen W := (continuousOn_extChartAt (I := I) c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) (hO.inter Metric.isOpen_ball)
  have hcW : c ∈ W := ⟨mem_extChartAt_source c, ⟨hc, ENNReal.lt_add_right
    (T.chartDensity_ne_top c hc) one_ne_zero⟩, Metric.mem_ball_self one_pos⟩
  have hy : ∀ y ∈ (extChartAt I c).symm ⁻¹' W ∩ (extChartAt I c).target,
      chartDensity T.frame c y < C ∧ y ∈ Metric.ball (extChartAt I c c) 1 := fun y hy => by
    have h := hy.1.2
    rw [mem_preimage, (extChartAt I c).right_inv hy.2] at h
    exact ⟨h.1.2, h.2⟩
  refine ⟨W, hW.mem_nhds hcW, ?_⟩
  rw [frameVolume_apply_of_subset _ c hW.measurableSet fun x hx => by
    rw [← extChartAt_source I]; exact hx.1]
  refine (chartVolume_le_mul T.frame c hW fun y h => (hy y h).1.le).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2
    ⟨(T.chartDensity_ne_top c hc).lt_top, ENNReal.one_lt_top⟩)
    ((measure_mono fun y h => (hy y h).2).trans_lt measure_ball_lt_top)

/-- The volume is positive on open sets. -/
instance isOpenPosMeasure_volume : T.volume.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨c, hc⟩ h0 => ?_⟩
  have ho := isOpen_extChartAt_target_of_boundaryless (I := I) c
  have hs : MeasurableSet (U ∩ (chartAt H c).source) :=
    (hU.inter (chartAt H c).open_source).measurableSet
  have h := measure_mono_null (inter_subset_left (t := (chartAt H c).source)) h0
  rw [frameVolume_apply_of_subset _ c hs inter_subset_right, chartVolume_apply _ c hs] at h
  have hO : IsOpen ((extChartAt I c).target ∩
      (extChartAt I c).symm ⁻¹' (U ∩ (chartAt H c).source)) :=
    (continuousOn_extChartAt_symm (I := I) c).isOpen_inter_preimage ho
      (hU.inter (chartAt H c).open_source)
  have h1 := (ae_restrict_iff' hO.measurableSet).1 ((lintegral_eq_zero_iff'
    (((T.continuousOn_chartDensity c).mono inter_subset_left).aemeasurable hO.measurableSet)).1 h)
  refine (hO.measure_pos (finBasis ℝ E).addHaar ⟨extChartAt I c c, mem_extChartAt_target c, ?_⟩).ne'
    (measure_eq_zero_iff_ae_notMem.2 (h1.mono fun y hy hs => ?_))
  · rw [mem_preimage, extChartAt_to_inv]
    exact ⟨hc, mem_chart_source H c⟩
  · have := T.toReal_chartDensity_pos c hs.1
    rw [hy hs, Pi.zero_apply, ENNReal.toReal_zero] at this
    exact lt_irrefl _ this

/-- An integral over the domain of a chart, computed in the chart. -/
theorem integral_chartVolume {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (c : M)
    {f : M → W} (hf : AEStronglyMeasurable f (chartVolume T.frame c)) :
    ∫ x, f x ∂chartVolume T.frame c = ∫ y in (extChartAt I c).target,
      (chartDensity T.frame c y).toReal • f ((extChartAt I c).symm y) ∂(finBasis ℝ E).addHaar := by
  have hT := measurableSet_extChartAt_target I c
  rw [show chartVolume T.frame c = Measure.map (extChartAt I c).symm
      ((((finBasis ℝ E).addHaar).restrict (extChartAt I c).target).withDensity
        (chartDensity T.frame c)) from rfl] at hf ⊢
  rw [integral_map (aemeasurable_extChartAt_symm c _ _) hf,
    integral_withDensity_eq_integral_toReal_smul₀ ((T.continuousOn_chartDensity c).aemeasurable hT)
      ((ae_restrict_iff' hT).2 (Filter.Eventually.of_forall fun y hy =>
        (T.chartDensity_ne_top c hy).lt_top))]

end FurtherProofs.InstantonKnot.MetricFrame

end
