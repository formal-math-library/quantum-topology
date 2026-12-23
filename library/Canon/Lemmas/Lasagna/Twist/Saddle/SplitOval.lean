/-
The small circle that the split family leaves above the line.
-/
import Canon.Lemmas.Lasagna.Twist.Saddle.SplitModel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The oval of the split family

At the time `1` the zeros of the split family off the line satisfy `1 + p² = 4 (1 - x²) p`.  So
they are the oval `x = sin θ / √2`, `p = 1 + cos² θ + cos θ √(2 + cos² θ)`, along which the
gradient of the level is a positive multiple of the velocity turned to the left.

## Main definitions and results

* `Lasagna.Saddle.splitOval`: the oval.
* `Lasagna.Saddle.fderiv_splitFn_one_splitOval`: the gradient along it.
* `Lasagna.Saddle.splitFn_one_eq_zero_iff`: the zeros at the time `1`.
-/

open scoped ContDiff Topology
open Set Filter
open Lasagna.Winding

noncomputable section

namespace Lasagna.Saddle

/-- The root in the height of the oval. -/
def ovalRoot (θ : ℝ) : ℝ := Real.sqrt (2 + Real.cos θ ^ 2)

/-- The height of the oval. -/
def ovalHeight (θ : ℝ) : ℝ := 1 + Real.cos θ ^ 2 + Real.cos θ * ovalRoot θ

/-- The oval above the line, clockwise from its top. -/
def splitOval (θ : ℝ) : ℂ :=
  ((Real.sin θ / Real.sqrt 2 : ℝ) : ℂ) + (ovalHeight θ : ℂ) * Complex.I

theorem re_splitOval (θ : ℝ) : (splitOval θ).re = Real.sin θ / Real.sqrt 2 := by
  simp [splitOval, Complex.sin_ofReal_re]

theorem im_splitOval (θ : ℝ) : (splitOval θ).im = ovalHeight θ := by simp [splitOval]

theorem ovalRoot_pos (θ : ℝ) : 0 < ovalRoot θ := Real.sqrt_pos.2 (by positivity)

theorem ovalRoot_sq (θ : ℝ) : ovalRoot θ ^ 2 = 2 + Real.cos θ ^ 2 := Real.sq_sqrt (by positivity)

theorem ovalHeight_pos (θ : ℝ) : 0 < ovalHeight θ := by
  have h := ovalRoot_sq θ
  have hR := ovalRoot_pos θ
  have h1 : (Real.cos θ * ovalRoot θ) ^ 2 < (1 + Real.cos θ ^ 2) ^ 2 := by
    rw [mul_pow, h]
    nlinarith
  have := abs_lt_of_sq_lt_sq h1 (by positivity)
  rw [ovalHeight]
  linarith [abs_lt.1 this]

theorem ovalHeight_le (θ : ℝ) : ovalHeight θ ≤ 4 := by
  have hR : ovalRoot θ ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by
    nlinarith [Real.sin_sq_add_cos_sq θ])
  have hc := Real.cos_le_one θ
  have hc' := Real.neg_one_le_cos θ
  rw [ovalHeight]
  nlinarith [ovalRoot_pos θ, mul_le_mul_of_nonneg_right hc (ovalRoot_pos θ).le]

theorem sq_re_splitOval (θ : ℝ) : 1 - (splitOval θ).re ^ 2 = (1 + Real.cos θ ^ 2) / 2 := by
  rw [re_splitOval, div_pow, Real.sq_sqrt zero_le_two]
  linarith [Real.sin_sq_add_cos_sq θ]

theorem abs_re_splitOval_lt (θ : ℝ) : |(splitOval θ).re| < 1 :=
  (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_re_splitOval θ, sq_nonneg (Real.cos θ)])

theorem heightBump_splitOval (θ : ℝ) :
    heightBump (splitOval θ).re = 1 - (splitOval θ).re ^ 2 :=
  heightBump_eq (by nlinarith [sq_re_splitOval θ, sq_nonneg (Real.cos θ)])

/-- The equation of the oval. -/
theorem one_add_sq_splitOval (θ : ℝ) :
    1 + (splitOval θ).im ^ 2 = 4 * heightBump (splitOval θ).re * (splitOval θ).im := by
  rw [heightBump_splitOval, sq_re_splitOval, im_splitOval, ovalHeight]
  linear_combination Real.cos θ ^ 2 * ovalRoot_sq θ

/-- The oval lies in the level at the time `1`. -/
theorem splitFn_one_splitOval (θ : ℝ) : splitFn (1, splitOval θ) = 0 := by
  have h := one_add_sq_splitOval θ
  rw [splitFn_one, hump]
  field_simp
  linear_combination (splitOval θ).im * h

theorem contDiff_splitOval : ContDiff ℝ ∞ splitOval := by
  have hR : ContDiff ℝ ∞ ovalRoot :=
    (contDiff_const.add (Real.contDiff_cos.pow 2)).sqrt fun θ => by positivity
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.div_const _)).add
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.add (Real.contDiff_cos.pow 2)).add
      (Real.contDiff_cos.mul hR))).mul contDiff_const)

theorem periodic_splitOval : Function.Periodic splitOval (2 * Real.pi) := fun θ => by
  simp [splitOval, ovalHeight, ovalRoot, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the oval. -/
theorem deriv_splitOval (θ : ℝ) : deriv splitOval θ = ((Real.cos θ / Real.sqrt 2 : ℝ) : ℂ) +
    ((-(Real.sin θ * (2 * Real.cos θ + ovalRoot θ + Real.cos θ ^ 2 / ovalRoot θ)) : ℝ) : ℂ) *
      Complex.I := by
  have hR := ovalRoot_pos θ
  have hroot : HasDerivAt ovalRoot
      ((2 * Real.cos θ * -Real.sin θ) / (2 * ovalRoot θ)) θ := by
    refine ((((Real.hasDerivAt_cos θ).pow 2).const_add 2).sqrt
      (show (2 : ℝ) + Real.cos θ ^ 2 ≠ 0 by positivity)).congr_deriv ?_
    simp [ovalRoot]
  have hh : HasDerivAt ovalHeight
      (-(Real.sin θ * (2 * Real.cos θ + ovalRoot θ + Real.cos θ ^ 2 / ovalRoot θ))) θ := by
    refine ((((Real.hasDerivAt_cos θ).pow 2).const_add 1).add
      ((Real.hasDerivAt_cos θ).mul hroot)).congr_deriv ?_
    field_simp
    ring
  exact ((((Real.hasDerivAt_sin θ).div_const _).ofReal_comp).add
    (hh.ofReal_comp.mul_const Complex.I)).deriv

/-- **The gradient along the oval is the velocity turned to the left**, times a positive factor. -/
theorem fderiv_splitFn_one_splitOval (θ : ℝ) (u : ℂ) :
    fderiv ℝ (fun w => splitFn (1, w)) (splitOval θ) u =
      2 * Real.sqrt 2 * ovalRoot θ * (splitOval θ).im / (1 + (splitOval θ).im ^ 2) *
        (u.im * (deriv splitOval θ).re - u.re * (deriv splitOval θ).im) := by
  set w := splitOval θ
  have hd : fderiv ℝ (fun z => splitFn (1, z)) w u = fderiv ℝ splitFn (1, w) (0, u) := by
    rw [show fderiv ℝ (fun z => splitFn (1, z)) w = _ from
      (((contDiff_splitFn.differentiable (by simp)) (1, w)).hasFDerivAt.comp w
        ((hasFDerivAt_const (1 : ℝ) w).prodMk (hasFDerivAt_id w))).fderiv]
    rfl
  have hb : deriv heightBump w.re = -(2 * w.re) := by
    have he : heightBump =ᶠ[𝓝 w.re] fun y => 1 - y ^ 2 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.sub (continuous_id.pow 2))
        ).mem_nhds (show w.re ∈ {y : ℝ | 1 / 10 < 1 - y ^ 2} from by
          show (1 : ℝ) / 10 < 1 - w.re ^ 2
          nlinarith [sq_re_splitOval θ, sq_nonneg (Real.cos θ)])] with y hy
      exact heightBump_eq (le_of_lt hy)
    rw [he.deriv_eq, ((hasDerivAt_pow 2 w.re).const_sub 1).deriv]
    simp
  have hp := ovalHeight_pos θ
  have hR := ovalRoot_pos θ
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [hd, fderiv_splitFn, depth, rise_late (show (1 / 2 : ℝ) ≤ 1 by norm_num),
    TwistModel.rise_eq_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 ≤ 1 by norm_num),
    (hasDerivAt_hump w.im).deriv, hb, hump, heightBump_splitOval, sq_re_splitOval, deriv_splitOval,
    re_splitOval, im_splitOval]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add]
  have hRs := ovalRoot_sq θ
  have hp2 : ovalHeight θ = 1 + Real.cos θ ^ 2 + Real.cos θ * ovalRoot θ := rfl
  field_simp
  grind

/-- The oval is immersed. -/
theorem deriv_splitOval_ne_zero (θ : ℝ) : deriv splitOval θ ≠ 0 := fun h => by
  have h' := deriv_splitOval θ
  rw [h] at h'
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add] at hre him
  have hc : Real.cos θ = 0 :=
    (div_eq_zero_iff.1 hre.symm).resolve_right (Real.sqrt_ne_zero'.2 two_pos)
  have hs : Real.sin θ ≠ 0 := fun hs => by nlinarith [Real.sin_sq_add_cos_sq θ]
  simp [hc, hs, (ovalRoot_pos θ).ne'] at him

/-- Distinct angles of a turn give distinct points. -/
theorem splitOval_eq_splitOval {s t : ℝ} (h : splitOval s = splitOval t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [re_splitOval, re_splitOval,
    div_left_inj' (Real.sqrt_ne_zero'.2 (two_pos : (0 : ℝ) < 2))] at hr
  have hc2 : Real.cos s ^ 2 = Real.cos t ^ 2 := by rw [Real.cos_sq', Real.cos_sq', hr]
  have hR : ovalRoot s = ovalRoot t := by rw [ovalRoot, ovalRoot, hc2]
  rw [im_splitOval, im_splitOval, ovalHeight, ovalHeight, hc2, hR, add_right_inj] at hi
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_right_cancel₀ (ovalRoot_pos t).ne' hi) hr)
  exact ⟨k, by rw [hk]; ring⟩

/-- **The zeros at the time `1`** are the line and the oval. -/
theorem splitFn_one_eq_zero_iff {w : ℂ} :
    splitFn (1, w) = 0 ↔ w.im = 0 ∨ w ∈ range splitOval := by
  constructor
  swap
  · rintro (h | ⟨θ, rfl⟩)
    · simp [splitFn_one, hump, h]
    · exact splitFn_one_splitOval θ
  intro h
  refine or_iff_not_imp_left.2 fun hp => ?_
  set p := w.im
  set b := heightBump w.re with hb
  have hden : (0 : ℝ) < 1 + p ^ 2 := by positivity
  have heq : 1 + p ^ 2 = 4 * b * p := by
    rw [splitFn_one, hump] at h
    field_simp at h
    refine mul_left_cancel₀ hp ?_
    linear_combination h
  obtain ⟨hb0, hb1⟩ := heightBump_mem w.re
  have hbhalf : 1 / 2 ≤ b := by
    by_contra hlt
    rcases lt_or_gt_of_ne hp with hp' | hp'
    · nlinarith
    · nlinarith [sq_nonneg (p - 1)]
  have hbx : b = 1 - w.re ^ 2 := heightBump_eq_of_half_le hbhalf
  set R := Real.sqrt (3 - 2 * w.re ^ 2) with hRdef
  have hR0 : 0 < R := Real.sqrt_pos.2 (by nlinarith)
  have hR2 : R ^ 2 = 3 - 2 * w.re ^ 2 := Real.sq_sqrt (by nlinarith)
  set c := (p - 2 * b) / R with hc
  have hc2 : c ^ 2 = 1 - 2 * w.re ^ 2 := by
    rw [hc, div_pow, hR2, div_eq_iff (by nlinarith)]
    rw [hbx] at heq ⊢
    linear_combination heq
  set z : ℂ := ⟨c, Real.sqrt 2 * w.re⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simp only [z]
    rw [mul_pow, Real.sq_sqrt zero_le_two, hc2]
    ring
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have e1 : Real.cos z.arg = c := by rw [Complex.cos_arg hz0, hz, div_one]
  have e2 : Real.sin z.arg = Real.sqrt 2 * w.re := by rw [Complex.sin_arg, hz, div_one]
  refine ⟨z.arg, Complex.ext ?_ ?_⟩
  · rw [re_splitOval, e2]
    field_simp
  · have hroot : ovalRoot z.arg = R := by
      rw [ovalRoot, e1, hc2, hRdef]
      ring_nf
    rw [im_splitOval, ovalHeight, e1, hroot, hc2, hc, div_mul_cancel₀ _ hR0.ne', hbx]
    ring

end Lasagna.Saddle

end
