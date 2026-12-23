/-
Bounds in Lebesgue spaces for averages over segments in a chart.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalAverage

/-!
# Averages over segments in a chart: bounds

Averages over segments in a chart are bounded from `L²` to `L⁴` and from `L⁴` to bounded functions,
for the volume of a frame.

## Main results

* `FurtherProofs.MonopoleKnot.exists_localAverage_pow_le`: from `L⁴` to bounded functions.
* `FurtherProofs.MonopoleKnot.exists_lintegral_localAverage_pow_le`: from `L²` to `L⁴`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Module Manifold Manifold.SobolevEmbedding

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {x₀ : Y} {ζ η : Y → ℝ} {R : ℝ} {κ : Space × Space × ℝ → ℝ}

omit [NormedSpace ℝ V] in
/-- The power of a Lebesgue norm is an integral. -/
theorem eLpNorm_pow_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → V) {n : ℕ}
    (hn : n ≠ 0) : eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := n) (by exact_mod_cast hn)
  simpa using h

omit [NormedSpace ℝ V] in
/-- The integrals of the powers of a function supported in a chart, on the manifold and in the
chart, are comparable. -/
theorem exists_lintegral_chartExtend_le (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (x₀ : Y)
    {S : Set Y} (hS : IsCompact S) (hsub : S ⊆ (extChartAt (𝓡 3) x₀).source) {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ≥0, ∀ q : Y → V, AEStronglyMeasurable q (frameVolume e) → (∀ x ∉ S, q x = 0) →
      ∫⁻ x, ‖chartExtend (𝓡 3) x₀ q x‖ₑ ^ n ≤ C * ∫⁻ y, ‖q y‖ₑ ^ n ∂frameVolume e ∧
      ∫⁻ y, ‖q y‖ₑ ^ n ∂frameVolume e ≤ C * ∫⁻ x, ‖chartExtend (𝓡 3) x₀ q x‖ₑ ^ n := by
  rw [extChartAt_source] at hsub
  obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := V) he x₀ hS hsub (p := n) (by simp)
  set μ := (finBasis ℝ Space).addHaar
  have hμ : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  have hc : Measure.addHaarScalarFactor μ volume ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  set c := Measure.addHaarScalarFactor μ volume
  have hint : ∀ f : Space → V, ∫⁻ x, ‖f x‖ₑ ^ n ∂μ = c * ∫⁻ x, ‖f x‖ₑ ^ n := fun f => by
    rw [hμ, lintegral_smul_measure]
    rfl
  refine ⟨max (c⁻¹ * C ^ n) (C ^ n * c), fun q hq hq0 => ?_⟩
  obtain ⟨-, h1, h2⟩ := hC q hq hq0
  have h1' := pow_le_pow_left' h1 n
  have h2' := pow_le_pow_left' h2 n
  rw [mul_pow, eLpNorm_pow_eq _ _ hn, eLpNorm_pow_eq _ _ hn, hint] at h1' h2'
  constructor
  · calc ∫⁻ x, ‖chartExtend (𝓡 3) x₀ q x‖ₑ ^ n
        = c⁻¹ * (c * ∫⁻ x, ‖chartExtend (𝓡 3) x₀ q x‖ₑ ^ n) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hc, ENNReal.coe_one, one_mul]
      _ ≤ c⁻¹ * (C ^ n * ∫⁻ y, ‖q y‖ₑ ^ n ∂frameVolume e) := by gcongr
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact_mod_cast le_max_left (c⁻¹ * C ^ n) (C ^ n * c)
  · refine h2'.trans ?_
    rw [← mul_assoc]
    gcongr
    exact_mod_cast le_max_right (c⁻¹ * C ^ n) (C ^ n * c)

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- An average is bounded by the sum over the segments of the reading of the function. -/
theorem exists_enorm_localAverage_le (hζ : IsChartCutoff x₀ ζ) (hκ : Continuous κ) (R : ℝ) :
    ∃ M : ℝ≥0, ∀ (u : Y → V) (y : Y), ‖localAverage x₀ ζ η R κ u y‖ₑ ≤ M *
      segmentSum R (fun x => ‖chartExtend (𝓡 3) x₀ (fun y => η y • u y) x‖ₑ)
        (extChartAt (𝓡 3) x₀ y) := by
  obtain ⟨M, hM⟩ := (hζ.isCompact_image.prod (isCompact_segments R)).exists_bound_of_continuousOn
    hκ.continuousOn
  obtain ⟨Z, hZ⟩ := hζ.hasCompactSupport.exists_bound_of_continuous hζ.contMDiff.continuous
  refine ⟨Z.toNNReal * M.toNNReal, fun u y => ?_⟩
  by_cases hy : y ∈ tsupport ζ
  · rw [localAverage, enorm_smul, ENNReal.coe_mul, mul_assoc]
    gcongr
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hZ y)
    · have hx : extChartAt (𝓡 3) x₀ y ∈ extChartAt (𝓡 3) x₀ '' tsupport ζ := ⟨y, hy, rfl⟩
      exact enorm_segmentAverage_le fun r hr =>
        (hM (extChartAt (𝓡 3) x₀ y, r) ⟨hx, hr⟩).trans (Real.le_coe_toNNReal M)
  · simp [localAverage_eq_zero hy]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The reading of a cut off smooth function is continuous. -/
theorem continuous_chartExtend {u : Y → V} (hη : IsChartCutoff x₀ η)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u) :
    Continuous (chartExtend (𝓡 3) x₀ fun y => η y • u y) :=
  ((contDiff_chartExtend_family hη (isSmoothFunctionFamily_const (P := ℝ) hu)).comp
    (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).continuous

variable [CompactSpace Y]

/-- The integral of a power of the reading of a cut off function. -/
theorem exists_lintegral_chartExtend_smul_le [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (hη : IsChartCutoff x₀ η) {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ≥0, ∀ u : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u →
      ∫⁻ x, ‖chartExtend (𝓡 3) x₀ (fun y => η y • u y) x‖ₑ ^ n ≤
        C * ∫⁻ y, ‖u y‖ₑ ^ n ∂frameVolume e := by
  obtain ⟨C, hC⟩ := exists_lintegral_chartExtend_le (V := V) he x₀ hη.hasCompactSupport.isCompact
    hη.tsupport_subset hn
  obtain ⟨Z, hZ⟩ := hη.hasCompactSupport.exists_bound_of_continuous hη.contMDiff.continuous
  refine ⟨C * Z.toNNReal ^ n, fun u hu => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have hm : AEStronglyMeasurable (fun y => η y • u y) (frameVolume e) :=
    ((hη.contMDiff.continuous.smul hu.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  refine (hC _ hm fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]).1.trans ?_
  rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun y => ?_
  rw [enorm_smul, mul_pow]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hZ y)

/-- **Averages are bounded by the norm in `L⁴`.** -/
theorem exists_localAverage_pow_le [T2Space Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (hζ : IsChartCutoff x₀ ζ) (hη : IsChartCutoff x₀ η) (hκ : Continuous κ) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ u : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u → ∀ y,
      ‖localAverage x₀ ζ η R κ u y‖ₑ ^ 4 ≤ C * ∫⁻ y, ‖u y‖ₑ ^ 4 ∂frameVolume e := by
  obtain ⟨M, hM⟩ := exists_enorm_localAverage_le (V := V) (η := η) hζ hκ R
  obtain ⟨A, hA⟩ := exists_segmentSum_pow_le R
  obtain ⟨B, hB⟩ := exists_lintegral_chartExtend_smul_le (V := V) he hη (n := 4) (by norm_num)
  refine ⟨M ^ 4 * (A * B), fun u hu y => ?_⟩
  calc ‖localAverage x₀ ζ η R κ u y‖ₑ ^ 4
      ≤ (M * segmentSum R (fun x => ‖chartExtend (𝓡 3) x₀ (fun y => η y • u y) x‖ₑ)
          (extChartAt (𝓡 3) x₀ y)) ^ 4 := by
        gcongr
        exact hM u y
    _ ≤ M ^ 4 * (A * (B * ∫⁻ y, ‖u y‖ₑ ^ 4 ∂frameVolume e)) := by
        rw [mul_pow]
        gcongr
        refine (hA _ (continuous_chartExtend hη hu).enorm.measurable _).trans ?_
        gcongr
        exact hB u hu
    _ = _ := by
        push_cast
        ring

/-- **Averages are bounded in `L⁴` by the norm in `L²`.** -/
theorem exists_lintegral_localAverage_pow_le [T2Space Y] [CompleteSpace V]
    (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (hζ : IsChartCutoff x₀ ζ) (hη : IsChartCutoff x₀ η) (hκ : ContDiff ℝ ∞ κ) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ u : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u →
      ∫⁻ y, ‖localAverage x₀ ζ η R κ u y‖ₑ ^ 4 ∂frameVolume e ≤
        C * (∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_enorm_localAverage_le (V := V) (η := η) hζ hκ.continuous R
  obtain ⟨A, hA⟩ := exists_lintegral_segmentSum_pow_le R
  obtain ⟨B, hB⟩ := exists_lintegral_chartExtend_smul_le (V := V) he hη (n := 2) (by norm_num)
  obtain ⟨C, hC⟩ := exists_lintegral_chartExtend_le (V := V) he x₀ hζ.hasCompactSupport.isCompact
    hζ.tsupport_subset (n := 4) (by norm_num)
  refine ⟨C * (M ^ 4 * (A * B ^ 2)), fun u hu => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (localAverage x₀ ζ η R κ u) :=
    (isSmoothFunctionFamily_localAverage (P := ℝ) (R := R) hζ hη hκ
      (isSmoothFunctionFamily_const hu)).comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  have hm : AEStronglyMeasurable (localAverage x₀ ζ η R κ u) (frameVolume e) :=
    (hs.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  refine (hC _ hm fun x hx => localAverage_eq_zero hx).2.trans ?_
  set g : Space → ℝ≥0∞ := fun x => ‖chartExtend (𝓡 3) x₀ (fun y => η y • u y) x‖ₑ
  have hpt : ∀ x, ‖chartExtend (𝓡 3) x₀ (localAverage x₀ ζ η R κ u) x‖ₑ ^ 4 ≤
      M ^ 4 * segmentSum R g x ^ 4 := fun x => by
    by_cases hx : x ∈ (extChartAt (𝓡 3) x₀).target
    · rw [chartExtend_apply x₀ _ hx, ← mul_pow]
      have h := hM u ((extChartAt (𝓡 3) x₀).symm x)
      rw [(extChartAt (𝓡 3) x₀).right_inv hx] at h
      gcongr
    · simp only [chartExtend, indicator_of_notMem hx]
      simp
  calc C * ∫⁻ x, ‖chartExtend (𝓡 3) x₀ (localAverage x₀ ζ η R κ u) x‖ₑ ^ 4
      ≤ C * ∫⁻ x, M ^ 4 * segmentSum R g x ^ 4 := by
        gcongr with x
        exact hpt x
    _ ≤ C * (M ^ 4 * (A * (B * ∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e) ^ 2)) := by
        rw [lintegral_const_mul' _ _ (by simp)]
        gcongr
        refine (hA g (continuous_chartExtend hη hu).enorm.measurable).trans ?_
        gcongr
        exact hB u hu
    _ = _ := by
        push_cast
        ring

end FurtherProofs.MonopoleKnot
