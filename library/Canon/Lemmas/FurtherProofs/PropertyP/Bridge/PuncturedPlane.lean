/-
The covering of a half plane without a point.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A half plane without a point

The half plane above `-i / 2` without the point `i` is covered by the half plane of negative real
parts, and `w ^ 2 + 1` has a square root there.

## Main definitions

* `FurtherProofs.PropertyP.puncturedPlaneMap`: the covering.
* `FurtherProofs.PropertyP.puncturedPlaneRoot`: the square root.
-/

open Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- The covering of the half plane above `-i / 2` without the point `i`. -/
def puncturedPlaneMap (s : ℂ) : ℂ := I * (1 + 2 * exp s) / (1 - exp s)

section PuncturedPlane

variable {s : ℂ} (hs : s.re < 0)

include hs

theorem one_sub_exp_ne_zero : 1 - exp s ≠ 0 := fun h => by
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_exp, norm_one] at h1
  exact (Real.exp_lt_one_iff.2 hs).ne h1.symm

theorem two_add_exp_mem : 2 + exp s ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (.inl ?_)
  have h1 := (Complex.abs_re_le_norm (exp s)).trans_lt (norm_exp s ▸ Real.exp_lt_one_iff.2 hs)
  rw [add_re, re_ofNat]
  linarith [(abs_lt.1 h1).1]

theorem hasStrictDerivAt_puncturedPlaneMap :
    HasStrictDerivAt puncturedPlaneMap (3 * I * exp s / (1 - exp s) ^ 2) s := by
  have h0 := one_sub_exp_ne_zero hs
  have h1 := (((hasStrictDerivAt_exp s).const_mul 2).const_add 1).const_mul I
  refine (h1.div ((hasStrictDerivAt_exp s).const_sub 1) h0).congr_deriv ?_
  congr 1
  ring

/-- The equation of two strands in these coordinates. -/
theorem puncturedPlaneMap_sq_add_one : puncturedPlaneMap s ^ 2 + 1 =
    -3 * exp s * (2 + exp s) / (1 - exp s) ^ 2 := by
  have h0 := one_sub_exp_ne_zero hs
  rw [puncturedPlaneMap, div_pow, div_add_one (pow_ne_zero 2 h0), mul_pow, I_sq]
  congr 1
  ring

theorem puncturedPlaneMap_sq_add_one_ne_zero : puncturedPlaneMap s ^ 2 + 1 ≠ 0 := by
  rw [puncturedPlaneMap_sq_add_one hs]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (exp_ne_zero _))
    (slitPlane_ne_zero (two_add_exp_mem hs))) (pow_ne_zero 2 (one_sub_exp_ne_zero hs))

theorem puncturedPlaneMap_add_ne_zero : puncturedPlaneMap s + 2 * I ≠ 0 := by
  have h0 := one_sub_exp_ne_zero hs
  rw [puncturedPlaneMap, div_add' _ _ _ h0]
  refine div_ne_zero (fun h => ?_) h0
  have h1 : 3 * I = 0 := by linear_combination h
  simp at h1

/-- The quotient of the distances to `i` and `-2 i`. -/
theorem puncturedPlaneMap_sub :
    puncturedPlaneMap s - I = exp s * (puncturedPlaneMap s + 2 * I) := by
  have h0 := one_sub_exp_ne_zero hs
  rw [puncturedPlaneMap]
  field_simp
  ring

theorem im_puncturedPlaneMap : -1 / 2 < (puncturedPlaneMap s).im := by
  set w := puncturedPlaneMap s with hw
  have h1 : ‖w - I‖ < ‖w + 2 * I‖ := by
    rw [puncturedPlaneMap_sub hs, norm_mul, norm_exp]
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 (puncturedPlaneMap_add_ne_zero hs))
      (Real.exp_lt_one_iff.2 hs)
  have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply] at h2
  simp at h2
  nlinarith

end PuncturedPlane

theorem continuousOn_puncturedPlaneMap : ContinuousOn puncturedPlaneMap {s | s.re < 0} :=
  fun _ hs => (hasStrictDerivAt_puncturedPlaneMap hs).hasDerivAt.continuousAt.continuousWithinAt

theorem puncturedPlaneMap_add (s : ℂ) :
    puncturedPlaneMap (s + 2 * Real.pi * I) = puncturedPlaneMap s := by
  rw [puncturedPlaneMap, exp_add, exp_two_pi_mul_I, mul_one, puncturedPlaneMap]

/-- The map reaches every point. -/
theorem exists_puncturedPlaneMap_eq {w : ℂ} (hw : -1 / 2 < w.im) (hw' : w ≠ I) :
    ∃ s : ℂ, s.re < 0 ∧ puncturedPlaneMap s = w := by
  have h0 : w + 2 * I ≠ 0 := fun h => by
    have h1 := congrArg im h
    simp at h1
    linarith
  have h1 : ‖w - I‖ < ‖w + 2 * I‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    nlinarith
  have h2 : (w - I) / (w + 2 * I) ≠ 0 := div_ne_zero (sub_ne_zero.2 hw') h0
  have h3 : (log ((w - I) / (w + 2 * I))).re < 0 := by
    rw [log_re, norm_div]
    exact Real.log_neg (by rw [← norm_div]; exact norm_pos_iff.2 h2)
      ((div_lt_one (norm_pos_iff.2 h0)).2 h1)
  refine ⟨log ((w - I) / (w + 2 * I)), h3, ?_⟩
  have h4 := one_sub_exp_ne_zero h3
  rw [puncturedPlaneMap, div_eq_iff h4, exp_log h2]
  linear_combination div_mul_cancel₀ (w - I) h0

/-- The points over one point are translates. -/
theorem exists_eq_of_puncturedPlaneMap_eq {s s' : ℂ} (hs : s.re < 0) (hs' : s'.re < 0)
    (h : puncturedPlaneMap s = puncturedPlaneMap s') : ∃ n : ℤ, s' = s + n * (2 * Real.pi * I) := by
  refine exp_eq_exp_iff_exists_int.1 (mul_right_cancel₀ (puncturedPlaneMap_add_ne_zero hs) ?_)
  rw [← puncturedPlaneMap_sub hs, h, puncturedPlaneMap_sub hs']

/-- A square root of `w ^ 2 + 1` on the covering. -/
def puncturedPlaneRoot (s : ℂ) : ℂ :=
  √3 * I * exp (s / 2) * exp (log (2 + exp s) / 2) / (1 - exp s)

theorem puncturedPlaneRoot_sq {s : ℂ} (hs : s.re < 0) :
    puncturedPlaneRoot s ^ 2 = puncturedPlaneMap s ^ 2 + 1 := by
  have h1 : exp (s / 2) ^ 2 = exp s := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h2 : exp (log (2 + exp s) / 2) ^ 2 = 2 + exp s := by
    rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      exp_log (slitPlane_ne_zero (two_add_exp_mem hs))]
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [puncturedPlaneMap_sq_add_one hs, puncturedPlaneRoot, div_pow, mul_pow, mul_pow, mul_pow, h1,
    h2, h3, I_sq]
  ring

theorem puncturedPlaneRoot_add (s : ℂ) :
    puncturedPlaneRoot (s + 2 * Real.pi * I) = -puncturedPlaneRoot s := by
  have h1 : exp ((s + 2 * Real.pi * I) / 2) = -exp (s / 2) := by
    rw [add_div, show 2 * (Real.pi : ℂ) * I / 2 = Real.pi * I by ring, exp_add, exp_pi_mul_I,
      mul_neg_one]
  rw [puncturedPlaneRoot, puncturedPlaneRoot, exp_add s, exp_two_pi_mul_I, mul_one, h1]
  ring

theorem continuousOn_puncturedPlaneRoot : ContinuousOn puncturedPlaneRoot {s | s.re < 0} := by
  have h1 : ContinuousOn (fun s => log (2 + exp s)) {s | s.re < 0} :=
    (Continuous.continuousOn (by fun_prop)).clog fun s hs => two_add_exp_mem hs
  exact ((Continuous.continuousOn (by fun_prop)).mul
    (continuous_exp.comp_continuousOn (h1.div_const 2))).div
      (Continuous.continuousOn (by fun_prop)) fun s hs => one_sub_exp_ne_zero hs

end FurtherProofs.PropertyP
