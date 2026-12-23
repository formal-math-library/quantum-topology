/-
A function on the plane with one zero, constant outside a strip and of norm one far out in it.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A function with one zero in a strip

The function `1 - exp (2 π w)` has the zero `0` in the strip where the imaginary part is less than
one half.  Away from this zero it is changed into a function which is `1` outside a smaller strip
and for small real parts, and which has norm one for large real parts.  So it winds once round zero
there.  Since the function is holomorphic near its zero, the quotient of its derivative with respect
to the conjugate variable by the function itself is smooth.

## Main definitions

* `FurtherProofs.PropertyP.windingAngle`: the angle of the function for large real parts.
* `FurtherProofs.PropertyP.windingFun`: the function.
* `FurtherProofs.PropertyP.windingRate`: the quotient.
-/

open scoped ComplexConjugate ContDiff Topology
open Complex (I exp)
open Real (pi)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The step from zero to one on the left, before the zero. -/
private def stepLeft (t : ℝ) : ℝ := Real.smoothTransition (2 * t + 3)

/-- The step from zero to one on the right, after the zero. -/
private def stepRight (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 2)

/-- The step from zero to one above the zero. -/
private def stepAbove (s : ℝ) : ℝ := Real.smoothTransition (8 * s - 1)

/-- The exponential function near the zero, cut off on both sides. -/
private def amplitude (t : ℝ) : ℝ := stepLeft t * (1 - stepRight t) * Real.exp (2 * pi * t)

/-- The angle of the function for large real parts, in turns: it rises from zero to one. -/
def windingAngle (s : ℝ) : ℝ :=
  1 / 2 + (1 - stepAbove s - stepAbove (-s)) * s + (stepAbove s - stepAbove (-s)) / 2

/-- A function with one zero, which is one outside a strip, and on its left end. -/
def windingFun (w : ℂ) : ℂ :=
  ((1 - stepRight w.re : ℝ) +
    (amplitude w.re + stepRight w.re : ℝ) * exp (2 * pi * windingAngle w.im * I)) /
      (1 + (stepAbove w.im + stepAbove (-w.im)) * amplitude w.re : ℝ)

private theorem contDiff_stepRight : ContDiff ℝ ∞ stepRight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem contDiff_stepAbove : ContDiff ℝ ∞ stepAbove :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem contDiff_amplitude : ContDiff ℝ ∞ amplitude :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (contDiff_const.sub contDiff_stepRight)).mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private theorem amplitude_nonneg (t : ℝ) : 0 ≤ amplitude t :=
  mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.2 (Real.smoothTransition.le_one _))) (Real.exp_pos _).le

private theorem stepAbove_nonneg (s : ℝ) : 0 ≤ stepAbove s := Real.smoothTransition.nonneg _

private theorem stepAbove_of_le {s : ℝ} (h : s ≤ 1 / 8) : stepAbove s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem stepAbove_of_ge {s : ℝ} (h : 1 / 4 ≤ s) : stepAbove s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem denominator_pos (w : ℂ) :
    0 < 1 + (stepAbove w.im + stepAbove (-w.im)) * amplitude w.re :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (add_nonneg (stepAbove_nonneg _)
    (stepAbove_nonneg _)) (amplitude_nonneg _))

theorem contDiff_windingAngle : ContDiff ℝ ∞ windingAngle := by
  have h1 := contDiff_stepAbove
  have h2 : ContDiff ℝ ∞ fun s => stepAbove (-s) := h1.comp contDiff_neg
  exact (contDiff_const.add (((contDiff_const.sub h1).sub h2).mul contDiff_id)).add
    ((h1.sub h2).div_const 2)

theorem windingAngle_of_abs_le {s : ℝ} (h : |s| ≤ 1 / 8) : windingAngle s = 1 / 2 + s := by
  rw [windingAngle, stepAbove_of_le (abs_le.1 h).2, stepAbove_of_le (by linarith [(abs_le.1 h).1])]
  ring

theorem windingAngle_of_le {s : ℝ} (h : s ≤ -1 / 4) : windingAngle s = 0 := by
  rw [windingAngle, stepAbove_of_le (by linarith), stepAbove_of_ge (by linarith)]
  ring

theorem windingAngle_of_ge {s : ℝ} (h : 1 / 4 ≤ s) : windingAngle s = 1 := by
  rw [windingAngle, stepAbove_of_ge h, stepAbove_of_le (by linarith)]
  ring

private theorem windingAngle_neg (s : ℝ) : windingAngle (-s) = 1 - windingAngle s := by
  rw [windingAngle, windingAngle, neg_neg]
  ring

private theorem windingAngle_mem {s : ℝ} (h : 0 ≤ s) :
    min s (1 / 2) ≤ windingAngle s - 1 / 2 ∧ windingAngle s ≤ 1 := by
  rcases le_total (1 / 4) s with h1 | h1
  · rw [windingAngle_of_ge h1]
    exact ⟨(min_le_right _ _).trans (by norm_num), le_rfl⟩
  · have h2 := stepAbove_nonneg s
    have h3 : stepAbove s ≤ 1 := Real.smoothTransition.le_one _
    rw [windingAngle, stepAbove_of_le (show -s ≤ 1 / 8 by linarith), min_eq_left (by linarith)]
    constructor <;> nlinarith

/-- The angle lies between zero and one. -/
theorem abs_windingAngle_sub_le (s : ℝ) : |windingAngle s - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]
  rcases le_total 0 s with h | h
  · have h1 := windingAngle_mem h
    have h2 : 0 ≤ min s (1 / 2) := le_min h (by norm_num)
    constructor <;> linarith
  · have h1 := windingAngle_mem (neg_nonneg.2 h)
    have h2 : 0 ≤ min (-s) (1 / 2) := le_min (neg_nonneg.2 h) (by norm_num)
    rw [windingAngle_neg] at h1
    constructor <;> linarith

/-- The angle is one half only near zero. -/
theorem windingAngle_ne {s : ℝ} (h : 1 / 8 ≤ |s|) : windingAngle s ≠ 1 / 2 := fun h0 => by
  rcases le_abs.1 h with h | h
  · have h1 := (windingAngle_mem (by linarith : 0 ≤ s)).1
    have h2 : 1 / 8 ≤ min s (1 / 2) := le_min h (by norm_num)
    linarith
  · have h1 := (windingAngle_mem (by linarith : 0 ≤ -s)).1
    have h2 : 1 / 8 ≤ min (-s) (1 / 2) := le_min h (by norm_num)
    rw [windingAngle_neg] at h1
    linarith

theorem contDiff_windingFun : ContDiff ℝ ∞ windingFun := by
  have h1 : ContDiff ℝ ∞ fun w : ℂ => stepRight w.re :=
    contDiff_stepRight.comp Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun w : ℂ => amplitude w.re :=
    contDiff_amplitude.comp Complex.reCLM.contDiff
  have h3 : ContDiff ℝ ∞ fun w : ℂ => stepAbove w.im :=
    contDiff_stepAbove.comp Complex.imCLM.contDiff
  have h4 : ContDiff ℝ ∞ fun w : ℂ => stepAbove (-w.im) :=
    contDiff_stepAbove.comp Complex.imCLM.contDiff.neg
  have h5 : ContDiff ℝ ∞ fun w : ℂ => exp (2 * pi * windingAngle w.im * I) :=
    Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_windingAngle.comp Complex.imCLM.contDiff))).mul contDiff_const)
  have h6 : ContDiff ℝ ∞ fun w : ℂ =>
      ((1 + (stepAbove w.im + stepAbove (-w.im)) * amplitude w.re : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add ((h3.add h4).mul h2))
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub h1)).add
    ((Complex.ofRealCLM.contDiff.comp (h2.add h1)).mul h5)).mul
      (h6.inv fun w => Complex.ofReal_ne_zero.2 (denominator_pos w).ne')

/-- The function is one outside the strip. -/
theorem windingFun_of_abs_im {w : ℂ} (h : 1 / 4 ≤ |w.im|) : windingFun w = 1 := by
  have h1 : stepAbove w.im + stepAbove (-w.im) = 1 ∧ exp (2 * pi * windingAngle w.im * I) = 1 := by
    rcases le_abs.1 h with h | h
    · rw [stepAbove_of_ge h, stepAbove_of_le (by linarith), windingAngle_of_ge h,
        Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
      simp
    · rw [stepAbove_of_ge h, stepAbove_of_le (by linarith), windingAngle_of_le (by linarith)]
      simp
  have h2 := Complex.ofReal_ne_zero.2 (denominator_pos w).ne'
  rw [windingFun, div_eq_one_iff_eq h2, h1.1, h1.2]
  push_cast
  ring

/-- The function is one on the left. -/
theorem windingFun_of_re_le {w : ℂ} (h : w.re ≤ -3 / 2) : windingFun w = 1 := by
  have h1 : stepRight w.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : stepLeft w.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [windingFun, amplitude, h1, h2]

/-- The function on the right. -/
theorem windingFun_of_le_re {w : ℂ} (h : 3 / 2 ≤ w.re) :
    windingFun w = exp (2 * pi * windingAngle w.im * I) := by
  have h1 : stepRight w.re = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [windingFun, amplitude, h1]

theorem norm_windingFun_eq_one {w : ℂ} (h : 3 / 2 ≤ |w.re|) : ‖windingFun w‖ = 1 := by
  rcases le_abs.1 h with h | h
  · rw [windingFun_of_le_re h]
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * pi * windingAngle w.im)
  · rw [windingFun_of_re_le (by linarith), norm_one]

/-- The function near its zero. -/
theorem windingFun_of_abs_le {w : ℂ} (h : |w.re| ≤ 1) (h' : |w.im| ≤ 1 / 8) :
    windingFun w = 1 - exp (2 * pi * w) := by
  have h1 : stepRight w.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [abs_le.1 h])
  have h2 : stepLeft w.re = 1 := Real.smoothTransition.one_of_one_le (by linarith [abs_le.1 h])
  have h3 : exp (2 * pi * w) = -(exp (2 * pi * w.re) * exp (2 * pi * windingAngle w.im * I)) := by
    have h4 : (2 * pi * w.re + 2 * pi * (1 / 2 + w.im : ℝ) * I : ℂ) = 2 * pi * w + pi * I := by
      push_cast
      linear_combination 2 * pi * Complex.re_add_im w
    rw [windingAngle_of_abs_le h', ← Complex.exp_add, h4, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one, neg_neg]
  rw [windingFun, amplitude, h1, h2, h3, stepAbove_of_le (abs_le.1 h').2,
    stepAbove_of_le (by linarith [(abs_le.1 h').1])]
  simp

/-- The zero. -/
theorem abs_lt_of_windingFun_eq_zero {w : ℂ} (h : windingFun w = 0) :
    |w.re| < 1 ∧ |w.im| < 1 / 8 := by
  set t := w.re with ht
  set a := stepLeft t with ha
  set b := stepRight t with hb
  have h0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have h1 : a ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ b := Real.smoothTransition.nonneg _
  have h3 : b ≤ 1 := Real.smoothTransition.le_one _
  have h5 : ((1 - b : ℝ) : ℂ) = -((amplitude t + b : ℝ) * exp (2 * pi * windingAngle w.im * I)) :=
    eq_neg_of_add_eq_zero_left ((div_eq_zero_iff.1 h).resolve_right
      (Complex.ofReal_ne_zero.2 (denominator_pos w).ne'))
  have h4 : 1 - b = amplitude t + b := by
    have h6 := congrArg norm h5
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
      show (2 * pi * windingAngle w.im * I : ℂ) = (2 * pi * windingAngle w.im : ℝ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 h3),
      Real.norm_of_nonneg (add_nonneg (amplitude_nonneg _) h2)] at h6
    exact h6
  have h7 : |t| < 1 := by
    unfold amplitude at h4
    by_contra! h5
    rcases le_abs.1 h5 with h6 | h6
    · have h7 : a = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have h8 : 1 < Real.exp (2 * pi * t) := Real.one_lt_exp_iff.2 (by positivity)
      rw [← ha, ← hb, h7, one_mul] at h4
      have h9 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h8.le)
      have h10 : b = 0 := by linarith
      rw [h10] at h4
      linarith
    · have h7 : b = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have h8 : Real.exp (2 * pi * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
      rw [← ha, ← hb, h7, sub_zero, add_zero, mul_one] at h4
      nlinarith [Real.exp_pos (2 * pi * t)]
  refine ⟨h7, ?_⟩
  have h8 : b = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [abs_lt.1 h7])
  rw [← h4, h8, sub_zero, Complex.ofReal_one, one_mul] at h5
  have h9 : Real.cos (2 * pi * (windingAngle w.im - 1 / 2)) = 1 := by
    have h10 := congrArg Complex.re (neg_eq_iff_eq_neg.2 h5)
    rw [show (2 * pi * windingAngle w.im * I : ℂ) = (2 * pi * windingAngle w.im : ℝ) * I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at h10
    rw [mul_sub, show 2 * pi * (1 / 2) = pi by ring, Real.cos_sub_pi, ← h10, neg_neg]
  have h10 := abs_le.1 (abs_windingAngle_sub_le w.im)
  have h11 := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])).1 h9
  by_contra! h12
  exact windingAngle_ne h12 (sub_eq_zero.1 ((mul_eq_zero.1 h11).resolve_left (by positivity)))

/-- Half the derivative with respect to the conjugate variable, divided by the function. -/
def windingRate (w : ℂ) : ℂ :=
  (fderiv ℝ windingFun w 1 + I * fderiv ℝ windingFun w I) / (2 * windingFun w)

/-- The function is holomorphic near its zero. -/
private theorem eventually_fderiv_windingFun {w : ℂ} (h : windingFun w = 0) :
    ∀ᶠ z in 𝓝 w, fderiv ℝ windingFun z 1 + I * fderiv ℝ windingFun z I = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt_of_windingFun_eq_zero h
  have h3 : ∀ᶠ z in 𝓝 w, windingFun z = 1 - exp (2 * pi * z) := by
    filter_upwards [(continuous_abs.comp Complex.continuous_re).continuousAt.eventually_lt
      continuousAt_const h1, (continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
      continuousAt_const h2] with z hz hz'
    exact windingFun_of_abs_le (le_of_lt hz) (le_of_lt hz')
  filter_upwards [h3.eventually_nhds] with z hz
  have h4 : HasDerivAt (fun w : ℂ => 1 - exp (2 * pi * w)) (-(exp (2 * pi * z) * (2 * pi))) z := by
    simpa using (((hasDerivAt_id z).const_mul (2 * pi : ℂ)).cexp).const_sub 1
  rw [Filter.EventuallyEq.fderiv_eq hz, (h4.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp
  linear_combination -(exp (2 * pi * z) * (2 * pi)) * Complex.I_sq

theorem fderiv_windingFun_add (w : ℂ) : fderiv ℝ windingFun w 1 + I * fderiv ℝ windingFun w I =
    2 * windingRate w * windingFun w := by
  by_cases h : windingFun w = 0
  · rw [(eventually_fderiv_windingFun h).self_of_nhds, h, mul_zero]
  · rw [windingRate]
    field_simp

theorem contDiff_windingRate : ContDiff ℝ ∞ windingRate := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases h : windingFun w = 0
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_fderiv_windingFun h] with z hz
    rw [windingRate, hz, zero_div]
  · have h1 := contDiff_windingFun.fderiv_right (m := ∞) (by simp)
    exact ((h1.clm_apply contDiff_const).add (contDiff_const.mul
      (h1.clm_apply contDiff_const))).contDiffAt.mul
      ((contDiff_const.mul contDiff_windingFun).contDiffAt.inv (mul_ne_zero two_ne_zero h))

private theorem windingRate_of_eventually {w : ℂ} (h : ∀ᶠ z in 𝓝 w, windingFun z = 1) :
    windingRate w = 0 := by
  simp [windingRate, Filter.EventuallyEq.fderiv_eq h]

theorem windingRate_of_lt_abs_im {w : ℂ} (h : 1 / 4 < |w.im|) : windingRate w = 0 := by
  refine windingRate_of_eventually ?_
  filter_upwards [continuousAt_const.eventually_lt
    (continuous_abs.comp Complex.continuous_im).continuousAt h] with z hz
  exact windingFun_of_abs_im (le_of_lt hz)

theorem fderiv_windingRate_of_lt_abs_im {w : ℂ} (h : 1 / 4 < |w.im|) :
    fderiv ℝ windingRate w = 0 := by
  have h1 : windingRate =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [continuousAt_const.eventually_lt
      (continuous_abs.comp Complex.continuous_im).continuousAt h] with z hz
    exact windingRate_of_lt_abs_im hz
  rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

theorem windingRate_of_re_lt {w : ℂ} (h : w.re < -3 / 2) : windingRate w = 0 := by
  refine windingRate_of_eventually ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually_lt continuousAt_const h] with z hz
  exact windingFun_of_re_le hz.le

/-- The derivative on the right. -/
theorem fderiv_windingFun_of_lt_re {w : ℂ} (h : 3 / 2 < w.re) (c : ℂ) : fderiv ℝ windingFun w c =
    2 * pi * (deriv windingAngle w.im * c.im : ℝ) * I * windingFun w := by
  have h1 : windingFun =ᶠ[𝓝 w] fun w => exp (2 * pi * windingAngle w.im * I) := by
    filter_upwards [continuousAt_const.eventually_lt Complex.continuous_re.continuousAt h] with z hz
    exact windingFun_of_le_re hz.le
  have h2 : HasFDerivAt (fun z : ℂ => windingAngle z.im) _ w :=
    (contDiff_windingAngle.differentiable (by simp) w.im).hasDerivAt.hasFDerivAt.comp w
      Complex.imCLM.hasFDerivAt
  have h3 : HasFDerivAt (fun w : ℂ => exp (2 * pi * windingAngle w.im * I)) _ w :=
    (((Complex.ofRealCLM.hasFDerivAt.comp w h2).const_mul (2 * pi : ℂ)).mul_const I).cexp
  rw [h1.fderiv_eq, windingFun_of_le_re h.le, h3.fderiv]
  simp
  ring

theorem windingRate_of_lt_re {w : ℂ} (h : 3 / 2 < w.re) :
    windingRate w = (-pi * deriv windingAngle w.im : ℝ) := by
  rw [windingRate, fderiv_windingFun_of_lt_re h, fderiv_windingFun_of_lt_re h,
    div_eq_iff (mul_ne_zero two_ne_zero (norm_ne_zero_iff.1 (by
      rw [norm_windingFun_eq_one (h.le.trans (le_abs_self _))]; simp)))]
  simp
  linear_combination (2 * pi * windingFun w * (deriv windingAngle w.im : ℝ)) * Complex.I_sq

/-- On both ends the function is covariantly constant for the imaginary part of the quotient. -/
theorem fderiv_windingFun_eq {w : ℂ} (h : 3 / 2 < |w.re|) (c : ℂ) :
    fderiv ℝ windingFun w c = 2 * I * (windingRate w * conj c).im * windingFun w := by
  rcases lt_abs.1 h with h | h
  · rw [fderiv_windingFun_of_lt_re h, windingRate_of_lt_re h, Complex.im_ofReal_mul,
      Complex.conj_im]
    push_cast
    ring
  · have h1 : windingFun =ᶠ[𝓝 w] fun _ => 1 := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually_lt continuousAt_const
        (show w.re < -3 / 2 by linarith)] with z hz
      exact windingFun_of_re_le hz.le
    rw [h1.fderiv_eq, windingRate_of_re_lt (by linarith)]
    simp

/-- On both ends the quotient is real and depends on the imaginary part alone. -/
theorem exists_fderiv_windingRate_eq {w : ℂ} (h : 3 / 2 < |w.re|) :
    ∃ r : ℝ, ∀ c : ℂ, fderiv ℝ windingRate w c = (r * c.im : ℝ) := by
  rcases lt_abs.1 h with h | h
  · have h1 : windingRate =ᶠ[𝓝 w] fun w => ((-pi * deriv windingAngle w.im : ℝ) : ℂ) := by
      filter_upwards [continuousAt_const.eventually_lt Complex.continuous_re.continuousAt h] with
        z hz
      exact windingRate_of_lt_re hz
    have h2 : HasFDerivAt (fun z : ℂ => -pi * deriv windingAngle z.im) _ w :=
      ((((contDiff_infty_iff_deriv.1 contDiff_windingAngle).2.differentiable (by simp)
        w.im).hasDerivAt.const_mul (-pi)).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt)
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp w h2
    refine ⟨-pi * deriv (deriv windingAngle) w.im, fun c => ?_⟩
    rw [h1.fderiv_eq]
    refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L c) h3.fderiv).trans ?_
    simp
    ring
  · have h1 : windingRate =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually_lt continuousAt_const
        (show w.re < -3 / 2 by linarith)] with z hz
      exact windingRate_of_re_lt hz
    exact ⟨0, fun c => by rw [h1.fderiv_eq]; simp⟩

end FurtherProofs.PropertyP
