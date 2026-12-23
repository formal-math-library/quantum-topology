/-
The integral of `log (1 - u) / u` over the unit interval.
-/
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The dilogarithm integral

The function `u ↦ log (1 - u) / u` is integrable over the open unit interval and its integral is
`-π² / 6`.  Term by term integration of the power series `-log (1 - u) = ∑ uⁿ⁺¹ / (n + 1)`
reduces this to Euler's value of `∑ 1 / n²`.

This is the analytic input for the coefficient `1 / 24` of the chord diagram with two crossing
chords in the Kontsevich integral of the hump.

## Main results

* `Kontsevich.integrableOn_log_one_sub_div`: integrability over `Set.Ioo 0 1`.
* `Kontsevich.integral_log_one_sub_div`: the value `-(π ^ 2 / 6)` of the integral.
-/

open MeasureTheory Set Real

namespace Kontsevich

/-- On the open unit interval `|log (1 - u) / u|` is at most `2 + 2 |log (1 - u)|`. -/
theorem abs_log_one_sub_div_le {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    |Real.log (1 - u) / u| ≤ 2 + 2 * |Real.log (1 - u)| := by
  have h1u : 0 < 1 - u := by linarith
  have hlog : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u.le (by linarith)
  rw [abs_div, abs_of_pos h0, abs_of_nonpos hlog, div_le_iff₀ h0]
  rcases le_or_gt u (1 / 2) with h | h
  · have h2 : -Real.log (1 - u) ≤ 2 * u := by
      have := Real.one_sub_inv_le_log_of_pos h1u
      have h3 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ h1u]
        nlinarith
      linarith
    nlinarith
  · nlinarith

/-- The function `u ↦ log (1 - u) / u` is integrable over the open unit interval. -/
theorem integrableOn_log_one_sub_div :
    IntegrableOn (fun u : ℝ => Real.log (1 - u) / u) (Ioo 0 1) := by
  have hg : IntegrableOn (fun u : ℝ => 2 + 2 * |Real.log (1 - u)|) (Ioo 0 1) := by
    have h1 : IntervalIntegrable (fun u : ℝ => Real.log (1 - u)) volume 0 1 := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
      simpa using this
    have h2 : IntegrableOn (fun u : ℝ => Real.log (1 - u)) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h1
    have h3 : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioo 0 1) :=
      integrableOn_const (by simp)
    exact h3.add (h2.abs.const_mul 2)
  refine Integrable.mono' hg ?_ ?_
  · exact ((Real.measurable_log.comp (measurable_const.sub measurable_id)).div
      measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
    intro u hu
    rw [Real.norm_eq_abs]
    exact abs_log_one_sub_div_le hu.1 hu.2

/-- The integral of `log (1 - u) / u` over the unit interval is `-π² / 6`. -/
theorem integral_log_one_sub_div :
    ∫ u in Ioo (0 : ℝ) 1, Real.log (1 - u) / u = -(π ^ 2 / 6) := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1) with hμ
  set F : ℕ → ℝ → ℝ := fun n u => u ^ n / (n + 1) with hF
  have hFint : ∀ n, Integrable (F n) μ := by
    intro n
    have : Continuous (F n) := by
      simp only [hF]
      fun_prop
    exact (this.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hval : ∀ n : ℕ, ∫ u, F n u ∂μ = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    simp only [hF, hμ]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div, integral_pow]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    simp
  have hnorm : ∀ n : ℕ, ∫ u, ‖F n u‖ ∂μ = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    rw [← hval n]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro u hu
    simp only [hF]
    rw [Real.norm_of_nonneg]
    have := hu.1
    positivity
  have hzeta : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
    simpa using this
  have hsum : Summable fun n => ∫ u, ‖F n u‖ ∂μ := by
    simp only [hnorm]
    exact hzeta.summable
  have h1 := hasSum_integral_of_summable_integral_norm hFint hsum
  simp only [hval] at h1
  have h2 : ∫ u, ∑' n, F n u ∂μ = π ^ 2 / 6 := h1.unique hzeta
  have h3 : ∫ u, ∑' n, F n u ∂μ = ∫ u, -(Real.log (1 - u) / u) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro u hu
    have habs : |u| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have hs := (Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const u
    have hu0 : u ≠ 0 := hu.1.ne'
    have : (fun n : ℕ => u ^ (n + 1) / ((n : ℝ) + 1) / u) = fun n => F n u := by
      funext n
      simp only [hF]
      field_simp
      ring
    rw [this] at hs
    change ∑' n, F n u = -(Real.log (1 - u) / u)
    rw [hs.tsum_eq]
    ring
  rw [h3, integral_neg] at h2
  linarith

end Kontsevich
