/-
A smooth cut of the line to one period.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A cut of the line to one period

A smooth function supported near `[0, 2π]`, equal to `1` away from the ends, whose values at `t`
and `t + 2π` add up to `1` near `0`.  Against functions that agree at `t` and `t + 2π` near `0` it
integrates like the indicator of `[0, 2π]`.

## Main definitions

* `GaugeAnalysis.timeCut`.

## Main results

* `GaugeAnalysis.integral_timeCut_mul`: the integral over a period.
-/

open scoped ContDiff
open Set MeasureTheory

noncomputable section

namespace GaugeAnalysis

/-- The cut of width `η` to one period. -/
def timeCut (η t : ℝ) : ℝ :=
  Real.smoothTransition ((t + η) / (2 * η)) -
    Real.smoothTransition ((t - 2 * Real.pi + η) / (2 * η))

/-- The cut is smooth. -/
theorem contDiff_timeCut (η : ℝ) : ContDiff ℝ ∞ (timeCut η) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).sub
    (Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _))

variable {η : ℝ}

/-- The cut vanishes outside the period widened by `η`. -/
theorem timeCut_eq_zero (hη : 0 < η) {t : ℝ} (ht : t ∉ Ioo (-η) (2 * Real.pi + η)) :
    timeCut η t = 0 := by
  have h2π := Real.two_pi_pos
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht | ht
  · rw [timeCut, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
  · rw [timeCut, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), sub_self]

/-- The cut is `1` away from the ends of the period. -/
theorem timeCut_eq_one (hη : 0 < η) {t : ℝ} (ht : t ∈ Icc η (2 * Real.pi - η)) :
    timeCut η t = 1 := by
  rw [timeCut, Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith)).2 (by linarith [ht.1])),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith)), sub_zero]

/-- The two ends of the cut add up to `1`. -/
theorem timeCut_add_two_pi (hη : 0 < η) (hη' : η ≤ Real.pi) {t : ℝ} (ht : t ∈ Icc (-η) η) :
    timeCut η t + timeCut η (t + 2 * Real.pi) = 1 := by
  simp only [timeCut, add_sub_cancel_right]
  rw [Real.smoothTransition.zero_of_nonpos (x := (t - 2 * Real.pi + η) / (2 * η))
      (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith)),
    Real.smoothTransition.one_of_one_le (x := (t + 2 * Real.pi + η) / (2 * η))
      ((one_le_div (by linarith)).2 (by linarith [ht.1]))]
  ring

/-- **The cut integrates over a period** functions that agree at `t` and `t + 2π` near `0`. -/
theorem integral_timeCut_mul (hη : 0 < η) (hη' : η ≤ Real.pi) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-η) (2 * Real.pi + η)))
    (hper : ∀ t ∈ Icc (-η) η, F (t + 2 * Real.pi) = F t) :
    ∫ t, timeCut η t * F t = ∫ t in (0 : ℝ)..2 * Real.pi, F t := by
  have h2π := Real.two_pi_pos
  set G : ℝ → ℝ := fun t => timeCut η t * F t
  have hI : ∀ {a b}, -η ≤ a → a ≤ b → b ≤ 2 * Real.pi + η →
      IntervalIntegrable F volume a b ∧ IntervalIntegrable G volume a b := fun ha hab hb =>
    have h := hF.mono (Icc_subset_Icc ha hb)
    ⟨h.intervalIntegrable_of_Icc hab,
      ((contDiff_timeCut η).continuous.continuousOn.mul h).intervalIntegrable_of_Icc hab⟩
  have hsupp : Function.support G ⊆ Ioc (-η) (2 * Real.pi + η) := fun t ht => by
    by_contra h
    refine ht ?_
    simp only [G, timeCut_eq_zero hη fun h' => h (Ioo_subset_Ioc_self h'), zero_mul]
  have iF0 := (hI (a := -η) (b := η) le_rfl (by linarith) (by linarith)).1
  have iG0 := (hI (a := -η) (b := η) le_rfl (by linarith) (by linarith)).2
  have iFm := (hI (a := η) (b := 2 * Real.pi - η) (by linarith) (by linarith) (by linarith)).1
  have iGm := (hI (a := η) (b := 2 * Real.pi - η) (by linarith) (by linarith) (by linarith)).2
  have iG1 := (hI (a := 2 * Real.pi - η) (b := 2 * Real.pi + η) (by linarith) (by linarith)
    le_rfl).2
  have iGs : IntervalIntegrable (fun t => timeCut η (t + 2 * Real.pi) * F t) volume (-η) η :=
    (((contDiff_timeCut η).continuous.comp (continuous_id.add continuous_const)).continuousOn.mul
      (hF.mono (Icc_subset_Icc le_rfl (by linarith)))).intervalIntegrable_of_Icc (by linarith)
  have e0 : ∫ t, G t = ∫ t in -η..2 * Real.pi + η, G t :=
    (intervalIntegral.integral_eq_integral_of_support_subset hsupp).symm
  have e1 : ∫ t in η..2 * Real.pi - η, G t = ∫ t in η..2 * Real.pi - η, F t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [G, timeCut_eq_one hη ht, one_mul]
  have e2 : ∫ t in 2 * Real.pi - η..2 * Real.pi + η, G t =
      ∫ t in -η..η, timeCut η (t + 2 * Real.pi) * F t := by
    have h := intervalIntegral.integral_comp_add_right (a := -η) (b := η) G (2 * Real.pi)
    rw [show -η + 2 * Real.pi = 2 * Real.pi - η by ring, add_comm η] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [G, hper t ht]
  have e3 : (∫ t in -η..η, G t) + ∫ t in -η..η, timeCut η (t + 2 * Real.pi) * F t =
      ∫ t in -η..η, F t := by
    rw [← intervalIntegral.integral_add iG0 iGs]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [G, ← add_mul, timeCut_add_two_pi hη hη' ht, one_mul]
  have e4 : ∫ t in 2 * Real.pi - η..2 * Real.pi, F t = ∫ t in -η..(0 : ℝ), F t := by
    have h := intervalIntegral.integral_comp_add_right (a := -η) (b := 0) F (2 * Real.pi)
    rw [show -η + 2 * Real.pi = 2 * Real.pi - η by ring, zero_add] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    exact hper t ⟨ht.1, ht.2.trans hη.le⟩
  have j1 := (hI (a := -η) (b := 0) le_rfl (by linarith) (by linarith)).1
  have j2 := (hI (a := 0) (b := 2 * Real.pi - η) (by linarith) (by linarith) (by linarith)).1
  have j3 := (hI (a := 2 * Real.pi - η) (b := 2 * Real.pi) (by linarith) (by linarith)
    (by linarith)).1
  have s1 := intervalIntegral.integral_add_adjacent_intervals iF0 iFm
  have s2 := intervalIntegral.integral_add_adjacent_intervals j1 j2
  have s3 := intervalIntegral.integral_add_adjacent_intervals j2 j3
  have s4 := intervalIntegral.integral_add_adjacent_intervals iG0 iGm
  have s5 := intervalIntegral.integral_add_adjacent_intervals (iG0.trans iGm) iG1
  rw [e0]
  linarith

end GaugeAnalysis

end
