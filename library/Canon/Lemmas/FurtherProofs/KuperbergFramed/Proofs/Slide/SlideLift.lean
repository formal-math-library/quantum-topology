/-
The line and the slid line in logarithmic coordinates.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlidePlace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The slid line in logarithmic coordinates

In the chart of a slide one circle is the line `x = 2`, run through downwards, which is pushed over
the unit disc. Both lines are off this disc. With `v = exp (i z)` the plane without the disc becomes
a half plane. Before the disc the two lines have the same lifts, and behind the disc they differ by
the period.

## Main definitions

* `slideLift c p y`: the logarithm of the point of the graph of `p` at the height `-y`.
* `slideTurn c p y`: the direction of this curve.

## Main results

* `hasDerivAt_slideLift`: the velocity of the curve.
* `slideLift_before`, `slideLift_behind`: the two lines.
* `slideLift_copy`: the points of the slid line on a ray.
-/

open Set Filter
open scoped Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The number `z` with `exp (i z) = p y - i y` and real part less than a half turn from `c`. -/
def slideLift (c : ℝ) (p : ℝ → ℝ) (y : ℝ) : ℂ :=
  c - Complex.I * Complex.log (Complex.exp (-(c * Complex.I)) * ⟨p y, -y⟩)

/-- The angle of the velocity of `slideLift c p`, in full turns. -/
def slideTurn (c : ℝ) (p : ℝ → ℝ) (y : ℝ) : ℝ :=
  -1 / 2 + Real.arctan (deriv p y) / (2 * π) - (slideLift c p y).re / (2 * π)

variable {c y : ℝ} {p : ℝ → ℝ}

theorem slideLift_re : (slideLift c p y).re =
    c + (Complex.exp (-(c * Complex.I)) * ⟨p y, -y⟩).arg := by
  simp [slideLift, Complex.log_im]

theorem slideLift_im : (slideLift c p y).im = -Real.log ‖(⟨p y, -y⟩ : ℂ)‖ := by
  have h1 : ‖Complex.exp (-(c * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  simp [slideLift, Complex.log_re, h1]

theorem exp_slideLift (h0 : (⟨p y, -y⟩ : ℂ) ≠ 0) :
    Complex.exp (Complex.I * slideLift c p y) = ⟨p y, -y⟩ := by
  have h1 : Complex.I * slideLift c p y = c * Complex.I +
      Complex.log (Complex.exp (-(c * Complex.I)) * ⟨p y, -y⟩) := by
    rw [slideLift, mul_sub, ← mul_assoc, Complex.I_mul_I]
    ring
  rw [h1, Complex.exp_add, Complex.exp_log (mul_ne_zero (Complex.exp_ne_zero _) h0), ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- **The velocity of the lift.** -/
theorem hasDerivAt_slideLift (hp : DifferentiableAt ℝ p y)
    (h0 : Complex.exp (-(c * Complex.I)) * ⟨p y, -y⟩ ∈ Complex.slitPlane) : ∃ ρ : ℝ, 0 < ρ ∧
      HasDerivAt (slideLift c p)
        (ρ * Complex.exp ((2 * π * slideTurn c p y : ℝ) * Complex.I)) y := by
  have h1 : HasDerivAt (fun y : ℝ => (⟨p y, -y⟩ : ℂ)) (deriv p y - Complex.I) y := by
    have h2 : (fun y : ℝ => (⟨p y, -y⟩ : ℂ)) = fun y : ℝ => (p y : ℂ) - y * Complex.I := by
      funext y
      rw [Complex.mk_eq_add_mul_I]
      push_cast
      ring
    have h3 : HasDerivAt (fun y : ℝ => (p y : ℂ) - y * Complex.I) (deriv p y - 1 * Complex.I) y :=
      hp.hasDerivAt.ofReal_comp.sub
        ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
    rw [one_mul] at h3
    rwa [h2]
  have hv : (⟨p y, -y⟩ : ℂ) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h0)
  have h2 := (((h1.const_mul (Complex.exp (-(c * Complex.I)))).clog_real h0).const_mul
    Complex.I).const_sub (c : ℂ)
  set d := deriv p y
  set z := slideLift c p y with hz
  have h3 : (d - Complex.I : ℂ) = Real.sqrt (1 + d ^ 2) *
      Complex.exp ((Real.arctan d - π / 2 : ℝ) * Complex.I) := by
    have h4 : Real.sqrt (1 + d ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two,
        Real.sin_arctan]
      simp
      field_simp
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two,
        Real.cos_arctan]
      simp
      field_simp
  refine ⟨Real.sqrt (1 + d ^ 2) * Real.exp z.im, by positivity, h2.congr_deriv ?_⟩
  have h5 : (⟨p y, -y⟩ : ℂ) = Complex.exp (Complex.I * z) := (exp_slideLift hv).symm
  have h6 : -(Complex.I * z) = (z.im : ℂ) + (-z.re : ℝ) * Complex.I := by
    apply Complex.ext <;> simp
  have h7 : -Complex.I = Complex.exp ((-(π / 2) : ℝ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_two]
      simp
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
      simp
  have h8 : ((2 * π * slideTurn c p y : ℝ) : ℂ) * Complex.I = (-(π / 2) : ℝ) * Complex.I +
      ((Real.arctan d - π / 2 : ℝ) * Complex.I + (-z.re : ℝ) * Complex.I) := by
    rw [slideTurn, ← hz, ← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 2
    field_simp
    ring
  rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _), h3, h5, div_eq_mul_inv, ← Complex.exp_neg, h6,
    Complex.exp_add, h8, Complex.exp_add, Complex.exp_add, ← h7, Complex.ofReal_mul,
    Complex.ofReal_exp]
  ring

/-- The profile is constant to first order where it has one of its two extreme values. -/
theorem deriv_slideProfile_eq_zero (hy : |y| ≤ 2 ∨ 3 ≤ |y|) : deriv slideProfile y = 0 := by
  rcases hy with h | h
  · exact IsLocalMin.deriv_eq_zero (.of_forall fun x => by
      rw [slideProfile_of_le h]
      exact (slideProfile_mem x).1)
  · exact IsLocalMax.deriv_eq_zero (.of_forall fun x => by
      rw [slideProfile_of_ge h]
      exact (slideProfile_mem x).2)

theorem exp_neg_pi_mul (v : ℂ) : Complex.exp (-((π : ℝ) * Complex.I)) * v = -v := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- The line, turned back by the angle `0`, is off the negative axis. -/
theorem line_mem_slitPlane (y : ℝ) :
    Complex.exp (-((0 : ℝ) * Complex.I)) * ⟨2, -y⟩ ∈ Complex.slitPlane := by
  simp [Complex.mem_slitPlane_iff]

/-- The slid line, turned back by the angle `π`, is off the negative axis. -/
theorem slidLine_mem_slitPlane (y : ℝ) :
    Complex.exp (-((π : ℝ) * Complex.I)) * ⟨slideProfile y, -y⟩ ∈ Complex.slitPlane := by
  rw [exp_neg_pi_mul, Complex.mem_slitPlane_iff]
  by_cases hy : y = 0
  · exact .inl (by rw [Complex.neg_re, slideProfile_of_le (by simp [hy])]; norm_num)
  · exact .inr (by simpa using hy)

/-- Both lines are outside the unit disc, and near it. -/
theorem slideLift_im_mem (h2 : 2 ≤ ‖(⟨p y, -y⟩ : ℂ)‖) (hp : |p y| ≤ 2) (hy : |y| ≤ 4) :
    (slideLift c p y).im ∈ Ioo (-Real.log 5) 0 := by
  have h3 : ‖(⟨p y, -y⟩ : ℂ)‖ < 5 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    refine (Real.sqrt_lt' (by norm_num)).2 ?_
    nlinarith [abs_le.1 hp, abs_le.1 hy]
  rw [slideLift_im]
  exact ⟨neg_lt_neg (Real.log_lt_log (by linarith) h3),
    neg_neg_of_pos (Real.log_pos (by linarith))⟩

/-- The lifts of the two lines have the same height where the lines agree. -/
theorem slideLift_slideProfile_im (hy : 3 ≤ |y|) {c' : ℝ} :
    (slideLift c slideProfile y).im = (slideLift c' (fun _ => 2) y).im := by
  rw [slideLift_im, slideLift_im, slideProfile_of_ge hy]

/-- **Before the disc** the two lines have the same lift. -/
theorem slideLift_before (hy : y ≤ -3) :
    slideLift π slideProfile y = slideLift 0 (fun _ => 2) y ∧
      slideTurn π slideProfile y = slideTurn 0 (fun _ => 2) y := by
  have h1 : 3 ≤ |y| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have h2 : (slideLift π slideProfile y).re = (slideLift 0 (fun _ => 2) y).re := by
    rw [slideLift_re, slideLift_re, exp_neg_pi_mul, slideProfile_of_ge h1,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using by linarith)]
    simp
  refine ⟨Complex.ext h2 (slideLift_slideProfile_im h1), ?_⟩
  rw [slideTurn, slideTurn, h2, deriv_slideProfile_eq_zero (.inr h1), deriv_const]

/-- **Behind the disc** the lifts differ by the period. -/
theorem slideLift_behind (hy : 3 ≤ y) :
    slideLift π slideProfile y = slideLift 0 (fun _ => 2) y + (2 * π : ℝ) ∧
      slideTurn π slideProfile y = slideTurn 0 (fun _ => 2) y - 1 := by
  have h1 : 3 ≤ |y| := hy.trans (le_abs_self y)
  have h2 : (slideLift π slideProfile y).re = (slideLift 0 (fun _ => 2) y).re + 2 * π := by
    rw [slideLift_re, slideLift_re, exp_neg_pi_mul, slideProfile_of_ge h1,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using by linarith)]
    simp
    ring
  refine ⟨Complex.ext (by rw [h2, Complex.add_re, Complex.ofReal_re]) ?_, ?_⟩
  · rw [Complex.add_im, Complex.ofReal_im, add_zero, slideLift_slideProfile_im h1]
  · rw [slideTurn, slideTurn, h2, deriv_slideProfile_eq_zero (.inr h1), deriv_const]
    field_simp
    ring

/-- **The slid line on a ray** with the direction `u`. -/
theorem slideLift_copy {r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioo 0 (2 * π)) (h1 : r * Real.cos u = -2)
    (h2 : |r * Real.sin u| ≤ 2) :
    slideLift π slideProfile (-(r * Real.sin u)) = u - Complex.I * Real.log r ∧
      slideTurn π slideProfile (-(r * Real.sin u)) = -1 / 2 - u / (2 * π) := by
  have h3 : |-(r * Real.sin u)| ≤ 2 := by rwa [abs_neg]
  have h4 : (⟨slideProfile (-(r * Real.sin u)), - -(r * Real.sin u)⟩ : ℂ) =
      r * Complex.exp (u * Complex.I) := by
    rw [slideProfile_of_le h3, neg_neg, ← h1]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have h5 : (slideLift π slideProfile (-(r * Real.sin u))).re = u := by
    have h6 : -(r * Complex.exp (u * Complex.I)) = r * Complex.exp ((u - π : ℝ) * Complex.I) := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
    rw [slideLift_re, exp_neg_pi_mul, h4, h6, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I,
      (toIocMod_eq_self _).2 ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    ring
  refine ⟨Complex.ext (by simp [h5]) ?_, ?_⟩
  · rw [slideLift_im, h4, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    simp
  · rw [slideTurn, h5, deriv_slideProfile_eq_zero (.inl h3)]
    simp

end FurtherProofs.KuperbergFramed
