import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The logarithm of `sinh (x / 2) / (x / 2)`

The smooth even function that remains when `log x` is taken out of `log (2 sinh (x / 2))`.
-/

namespace GopakumarVafa

open Filter Set
open scoped Topology ContDiff

/-- `sinh x / x`, continued by `1` at the origin. -/
noncomputable def sinhDiv (x : ℝ) : ℝ := dslope Real.sinh 0 x

theorem sinhDiv_zero : sinhDiv 0 = 1 := by
  simp [sinhDiv, dslope_same]

theorem sinhDiv_of_ne {x : ℝ} (hx : x ≠ 0) : sinhDiv x = Real.sinh x / x := by
  rw [sinhDiv, dslope_of_ne _ hx, slope_def_field]
  simp

/-- `sinh x / x` is positive everywhere. -/
theorem sinhDiv_pos (x : ℝ) : 0 < sinhDiv x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sinhDiv_of_ne h.ne]
    exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.2 h) h
  · rw [sinhDiv_zero]; exact one_pos
  · rw [sinhDiv_of_ne h.ne']
    exact div_pos (Real.sinh_pos_iff.2 h) h

theorem sinhDiv_neg (x : ℝ) : sinhDiv (-x) = sinhDiv x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [sinhDiv_of_ne h, sinhDiv_of_ne (neg_ne_zero.2 h), Real.sinh_neg, neg_div_neg_eq]

/-- `sinh x / x` is real analytic on the whole line. -/
theorem analyticAt_sinhDiv (x : ℝ) : AnalyticAt ℝ sinhDiv x := by
  rcases eq_or_ne x 0 with rfl | h
  · obtain ⟨p, hp⟩ : AnalyticAt ℝ Real.sinh 0 := Real.analyticAt_sinh
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have : AnalyticAt ℝ (fun y => Real.sinh y / y) x :=
      Real.analyticAt_sinh.div analyticAt_id h
    refine this.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact (sinhDiv_of_ne hy).symm

/-- `log (sinh (x / 2) / (x / 2))`, with value `0` at the origin. -/
noncomputable def logSinhc (x : ℝ) : ℝ := Real.log (sinhDiv (x / 2))

@[simp] theorem logSinhc_zero : logSinhc 0 = 0 := by
  simp [logSinhc, sinhDiv_zero]

theorem logSinhc_neg (x : ℝ) : logSinhc (-x) = logSinhc x := by
  rw [logSinhc, neg_div, sinhDiv_neg, logSinhc]

/-- The logarithm of `sinh (x / 2) / (x / 2)` is smooth. -/
theorem contDiff_logSinhc {n : ℕ∞} : ContDiff ℝ n logSinhc := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have h : AnalyticAt ℝ (fun y => sinhDiv (y / 2)) x :=
    (analyticAt_sinhDiv (x / 2)).comp (f := fun y => y / 2) (analyticAt_id.div_const)
  exact (h.contDiffAt.log (sinhDiv_pos _).ne')

/-- For `x > 0`, `log (2 sinh (x / 2)) = log x + log (sinh (x / 2) / (x / 2))`. -/
theorem log_two_mul_sinh_half {x : ℝ} (hx : 0 < x) :
    Real.log (2 * Real.sinh (x / 2)) = Real.log x + logSinhc x := by
  have h2 : (0 : ℝ) < x / 2 := by linarith
  have hs := Real.sinh_pos_iff.2 h2
  rw [logSinhc, sinhDiv_of_ne h2.ne', Real.log_div hs.ne' h2.ne',
    Real.log_mul two_ne_zero hs.ne', Real.log_div hx.ne' two_ne_zero]
  ring

end GopakumarVafa
