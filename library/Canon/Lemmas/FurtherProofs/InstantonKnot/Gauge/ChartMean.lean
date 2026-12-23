/-
Square-integrable sections read in a gauge and in coordinates.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Coordinates

/-!
# Square-integrable sections in coordinates

A square-integrable section of a metric bundle, read in a gauge and in coordinates, is a
square-integrable function, and it depends linearly and continuously on the section.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_map_extChartAt_symm_le`: the volume in a chart.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_readLp`: sections in coordinates.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

/-- On compact sets the coordinates of a chart carry the volume of the vector space to a multiple of
the Riemannian volume at most. -/
theorem MetricFrame.exists_map_extChartAt_symm_le [BoundarylessManifold I M]
    (T : MetricFrame I M n) (c : M) {K : Set E} (hK : IsCompact K)
    (hKc : K ⊆ (extChartAt I c).target) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, (μ.restrict K).map (extChartAt I c).symm ≤ C • T.volume := by
  set φ := extChartAt I c
  set ν := (finBasis ℝ E).addHaar
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, μ = a • ν := ⟨_, Measure.isAddLeftInvariant_eq_smul _ ν⟩
  obtain ⟨δ, hδ, h1⟩ := hK.exists_forall_le' ((T.contDiffOn_toReal_chartDensity c).continuousOn.mono
    hKc) fun y hy => T.toReal_chartDensity_pos c (hKc hy)
  refine ⟨a * δ.toNNReal⁻¹, Measure.le_iff.2 fun s hs => ?_⟩
  have hm : MeasurableSet (φ.symm ⁻¹' s ∩ K) := by
    have h2 := (measurableSet_extChartAt_target_inter_preimage (I := I) c hs).inter hK.measurableSet
    rwa [inter_right_comm, inter_eq_right.2 hKc, inter_comm] at h2
  rw [Measure.map_apply_of_aemeasurable (((continuousOn_extChartAt_symm c).mono hKc).aemeasurable
    hK.measurableSet) hs, Measure.restrict_apply' hK.measurableSet, ha, mul_smul]
  refine mul_le_mul_right ?_ (a : ℝ≥0∞)
  calc ν (φ.symm ⁻¹' s ∩ K) = ∫⁻ _ in φ.symm ⁻¹' s ∩ K, 1 ∂ν := by simp
    _ ≤ ∫⁻ y in φ.symm ⁻¹' s ∩ K, (δ.toNNReal⁻¹ : ℝ≥0) * chartDensity T.frame c y ∂ν := by
      refine setLIntegral_mono' hm fun y hy => ?_
      have h2 : δ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hδ).ne'
      rw [ENNReal.coe_inv h2, ← ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 h2)
        ENNReal.coe_ne_top]
      exact mul_le_mul_right (ENNReal.ofReal_le_of_le_toReal (h1 y hy.2)) _
    _ ≤ (δ.toNNReal⁻¹ : ℝ≥0) * chartVolume T.frame c s := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, chartVolume_apply _ c hs]
      refine mul_le_mul_right (lintegral_mono_set fun y hy => ?_) _
      exact ⟨hKc hy.2, hy.1⟩
    _ ≤ _ := mul_le_mul_right (Measure.le_iff'.1 (le_iSup (fun c => chartVolume T.frame c) c) s) _

/-- **Sections in the mean, read in a gauge and in coordinates.** -/
theorem MetricBundle.exists_readLp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (k : T.Index)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : X → M} (hψ : AEMeasurable ψ μ) {C : ℝ≥0}
    (h : μ.map ψ ≤ C • T.volume) :
    ∃ L : Lp V 2 T.volume →L[ℝ] Lp V 2 μ, ∀ f, L f =ᵐ[μ] fun x => F.read k f (ψ x) := by
  let b := stdOrthonormalBasis ℝ V
  let A : M → V →L[ℝ] V := fun x => (F.turn k x).toContinuousLinearEquiv
  have hA : StronglyMeasurable A := by
    have h1 : A = fun x => ∑ j, ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (b j))
        (F.turn k x (b j)) := funext fun x => ContinuousLinearMap.ext fun v => by
      conv_lhs => rw [← b.sum_repr v, map_sum]
      rw [sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, b.repr_apply_apply]
      rfl
    rw [h1]
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (b j))).continuous.comp_stronglyMeasurable
        (F.stronglyMeasurable_turn k stronglyMeasurable_const)
  have hA' : MemLp A ∞ T.volume := memLp_top_of_bound hA.aestronglyMeasurable 1 <|
    ae_of_all _ fun x => (F.turn k x).toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨L, hL⟩ := PropertyP.Interior.exists_compLp hψ h V (p := 2)
  exact ⟨L ∘L fieldMulL T.volume A hA', fun f => (hL _).trans
    (PropertyP.Interior.ae_comp_of_map_le hψ h (coeFn_fieldMulL hA' f))⟩

end FurtherProofs.InstantonKnot
