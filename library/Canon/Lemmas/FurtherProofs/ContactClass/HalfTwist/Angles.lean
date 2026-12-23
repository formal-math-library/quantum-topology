/-
Values of the coordinates about two points of the plane.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Plane
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Values of the coordinates about two points

Elementary facts on `ratio` and `turn`: the exponential of `ratio ζ`, its real part near and far
from the points `1` and `-1`, and the size of `turn ζ` between them.

## Main results

* `HalfTwist.exp_ratio`: `exp (ratio ζ) = (1 + ζ) / (1 - ζ)`.
* `HalfTwist.abs_turn_lt`: between the two points the turn is less than a right angle.
-/

open Set Function Filter Topology

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {ζ : ℂ}

/-- The first coordinate is odd. -/
theorem ratio_neg (ζ : ℂ) : ratio (-ζ) = -ratio ζ := by
  simp [ratio, ← sub_eq_add_neg]

/-- The turn is even. -/
theorem turn_neg (ζ : ℂ) : turn (-ζ) = turn ζ := by
  simp [turn, ← sub_eq_add_neg]
  ring

/-- The number `1 + ζ` vanishes at `-1` only. -/
theorem add_one_ne_zero (h : ζ ≠ -1) : 1 + ζ ≠ 0 := fun h0 => h (by linear_combination h0)

/-- The number `1 - ζ` vanishes at `1` only. -/
theorem one_sub_ne_zero (h : ζ ≠ 1) : 1 - ζ ≠ 0 := sub_ne_zero.2 h.symm

/-- The exponential of the first coordinate. -/
theorem exp_ratio (h : ζ ≠ 1) (h' : ζ ≠ -1) : Complex.exp (ratio ζ) = (1 + ζ) / (1 - ζ) := by
  rw [ratio, Complex.exp_sub, Complex.exp_log (add_one_ne_zero h'),
    Complex.exp_log (one_sub_ne_zero h)]

/-- The real part of the first coordinate. -/
theorem re_ratio (ζ : ℂ) : (ratio ζ).re = Real.log ‖1 + ζ‖ - Real.log ‖1 - ζ‖ := by
  simp [ratio, Complex.log_re]

/-- The turn is the sum of the two arguments. -/
theorem turn_eq (ζ : ℂ) : turn ζ = (1 + ζ).arg + (1 - ζ).arg := by
  simp [turn, Complex.log_im]

/-- The imaginary part of the first coordinate is the difference of the two arguments. -/
theorem im_ratio (ζ : ℂ) : (ratio ζ).im = (1 + ζ).arg - (1 - ζ).arg := by
  simp [ratio, Complex.log_im]

/-- Sum and difference of the two arguments. -/
theorem turn_add_im_ratio (ζ : ℂ) : turn ζ + (ratio ζ).im = 2 * (1 + ζ).arg := by
  rw [turn_eq, im_ratio]
  ring

/-- The second coordinate of the strip is bounded. -/
theorem abs_add_lt {ν t : ℝ} (hν : |ν| ≤ 1) (ht : |t| < 3 / 2) (ζ : ℂ) :
    |(ν * (t + turn ζ) + (ratio ζ).im) / 16| < 1 := by
  have h1 := Complex.abs_arg_le_pi (1 + ζ)
  have h2 := Complex.abs_arg_le_pi (1 - ζ)
  have h3 := Real.pi_lt_d2
  have h4 : |turn ζ| ≤ 2 * Real.pi := by
    rw [turn_eq]
    linarith [abs_add_le (1 + ζ).arg (1 - ζ).arg]
  have h5 : |(ratio ζ).im| ≤ 2 * Real.pi := by
    rw [im_ratio]
    linarith [abs_sub (1 + ζ).arg (1 - ζ).arg]
  have h6 : |ν * (t + turn ζ)| ≤ 1 * (|t| + |turn ζ|) := by
    rw [abs_mul]
    exact mul_le_mul hν (abs_add_le _ _) (abs_nonneg _) zero_le_one
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num), div_lt_one (by norm_num)]
  linarith [abs_add_le (ν * (t + turn ζ)) (ratio ζ).im]

/-- **The turned point of a strip in the coordinates of a tube.** -/
theorem exp_turn_mul (h : ζ ≠ 1) (h' : ζ ≠ -1) (t k : ℝ) :
    Complex.exp ((t + turn ζ : ℝ) * Complex.I) * ((-(k * Real.exp (-(ratio ζ).re)) : ℝ) : ℂ) =
      k * ((ζ - 1) / (ζ + 1)) * Complex.exp ((t + 2 * (1 + ζ).arg : ℝ) * Complex.I) := by
  have h1 : (ζ - 1) / (ζ + 1) = -Complex.exp (-ratio ζ) := by
    rw [Complex.exp_neg, exp_ratio h h', inv_div, ← neg_div, neg_sub, add_comm]
  have h2 : Complex.exp (-ratio ζ) * Complex.exp ((ratio ζ).im * Complex.I) =
      Complex.exp (-((ratio ζ).re : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    linear_combination Complex.re_add_im (ratio ζ)
  rw [h1, ← turn_add_im_ratio]
  push_cast
  rw [← add_assoc, add_mul _ ((ratio ζ).im : ℂ), Complex.exp_add _ ((ratio ζ).im * Complex.I), ← h2]
  ring

/-- The product of the two numbers turns by the sum of the arguments. -/
theorem one_add_mul_one_sub (ζ : ℂ) :
    (1 + ζ) * (1 - ζ) = ‖(1 + ζ) * (1 - ζ)‖ * Complex.exp (turn ζ * Complex.I) := by
  rw [turn_eq, Complex.ofReal_add, add_mul ((1 + ζ).arg : ℂ), Complex.exp_add, norm_mul,
    Complex.ofReal_mul, mul_mul_mul_comm, Complex.norm_mul_exp_arg_mul_I,
    Complex.norm_mul_exp_arg_mul_I]

/-- Near `1` the real part of the first coordinate is large. -/
theorem quarter_le_re_ratio (h : 4 * ‖1 - ζ‖ < 3 * ‖1 + ζ‖) : 1 / 4 ≤ (ratio ζ).re := by
  rw [re_ratio]
  rcases eq_or_ne ζ 1 with rfl | h1
  · have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    linarith
  · have h2 : 0 < ‖1 - ζ‖ := norm_pos_iff.2 (one_sub_ne_zero h1)
    have h3 : 0 < ‖1 + ζ‖ := by linarith
    rw [← Real.log_div h3.ne' h2.ne']
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos h3 h2))
    rw [inv_div, le_sub_comm, div_le_iff₀ h3]
    linarith

/-- Where the real part of the first coordinate is positive, the real part is positive. -/
theorem re_pos_of_re_ratio_pos (h : 0 < (ratio ζ).re) : 0 < ζ.re := by
  rw [re_ratio] at h
  rcases eq_or_ne ζ 1 with rfl | h1
  · simp
  rcases eq_or_ne ζ (-1) with rfl | h2
  · have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  have h3 := (Real.log_lt_log_iff (norm_pos_iff.2 (one_sub_ne_zero h1))
    (norm_pos_iff.2 (add_one_ne_zero h2))).1 (by linarith)
  have h4 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at h4
  simp at h4
  linarith

/-- Between the two points the turn is the argument of the product, which has positive real
part. -/
theorem turn_eq_arg (h : |(ratio ζ).re| < 1 / 4) (hζ : ‖ζ‖ < 9 / 2) :
    0 < ((1 + ζ) * (1 - ζ)).re ∧ turn ζ = ((1 + ζ) * (1 - ζ)).arg := by
  have h1 : 3 * ‖1 + ζ‖ ≤ 4 * ‖1 - ζ‖ := by
    by_contra! h1
    exact (abs_lt.1 h).2.not_ge (quarter_le_re_ratio h1)
  have h2 : 3 * ‖1 - ζ‖ ≤ 4 * ‖1 + ζ‖ := by
    by_contra! h2
    have := quarter_le_re_ratio (ζ := -ζ) (by simpa [← sub_eq_add_neg] using h2)
    rw [ratio_neg, Complex.neg_re] at this
    linarith [(abs_lt.1 h).1]
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  have h5 := pow_lt_pow_left₀ hζ (norm_nonneg _) two_ne_zero
  simp only [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h3 h4 h5
  have h6 : ζ.re ^ 2 < 1 + ζ.im ^ 2 := by
    by_contra! h6
    have h7 : 50 * |ζ.re| ≤ 7 * (1 + (ζ.re * ζ.re + ζ.im * ζ.im)) := by
      rcases abs_cases ζ.re with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    have h8 : ζ.re ^ 2 = |ζ.re| ^ 2 := (sq_abs _).symm
    have h9 := abs_nonneg ζ.re
    nlinarith
  have h7 : 0 < ((1 + ζ) * (1 - ζ)).re := by
    simp
    nlinarith
  have h8 : 1 + ζ ≠ 0 := fun h => by simp [h] at h7
  have h9 : 1 - ζ ≠ 0 := fun h => by simp [h] at h7
  refine ⟨h7, ?_⟩
  rw [turn_eq]
  refine ((Complex.arg_mul_eq_add_arg_iff h8 h9).2 ?_).symm
  have a1 := Complex.neg_pi_lt_arg (1 + ζ)
  have a2 := Complex.arg_le_pi (1 + ζ)
  have a3 := Complex.neg_pi_lt_arg (1 - ζ)
  have a4 := Complex.arg_le_pi (1 - ζ)
  rcases lt_trichotomy ζ.im 0 with h0 | h0 | h0
  · have a5 : (1 + ζ).arg < 0 := Complex.arg_neg_iff.2 (by simpa using h0)
    have a6 : 0 ≤ (1 - ζ).arg := Complex.arg_nonneg_iff.2 (by simpa using h0.le)
    exact ⟨by linarith, by linarith⟩
  · rw [h0] at h6
    have h11 : -1 < ζ.re ∧ ζ.re < 1 := abs_lt.1 (by simpa using h6)
    have a5 : (1 + ζ).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [h0]⟩
    have a6 : (1 - ζ).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [h0]⟩
    rw [a5, a6]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have a5 : 0 ≤ (1 + ζ).arg := Complex.arg_nonneg_iff.2 (by simpa using h0.le)
    have a6 : (1 - ζ).arg < 0 := Complex.arg_neg_iff.2 (by simpa using h0)
    exact ⟨by linarith, by linarith⟩

/-- **Between the two points the turn is less than a right angle.** -/
theorem abs_turn_lt (h : |(ratio ζ).re| < 1 / 4) (hζ : ‖ζ‖ < 9 / 2) :
    |turn ζ| < Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := turn_eq_arg h hζ
  rw [h2]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)

/-- Half-way between the two points the turn is small. -/
theorem abs_turn_le (h : |(ratio ζ).re| < 1 / 64) (hζ : ‖ζ‖ < 9 / 2) :
    |turn ζ| ≤ 600 * |(ratio ζ).re| := by
  obtain ⟨h1, h2⟩ := turn_eq_arg (h.trans (by norm_num)) hζ
  have h3 : 1 + ζ ≠ 0 := fun h => by simp [h] at h1
  have h4 : 1 - ζ ≠ 0 := fun h => by simp [h] at h1
  set A := (ratio ζ).re with hA
  -- the real part is small
  have h5 : ‖1 + ζ‖ ^ 2 = Real.exp (2 * A) * ‖1 - ζ‖ ^ 2 := by
    rw [hA, re_ratio, two_mul, Real.exp_add, Real.exp_sub, Real.exp_log (norm_pos_iff.2 h3),
      Real.exp_log (norm_pos_iff.2 h4)]
    have := norm_pos_iff.2 h4
    field_simp
  have h6 : |Real.exp (2 * A) - 1| ≤ 4 * |A| := by
    have := Real.abs_exp_sub_one_le (x := 2 * A) (by rw [abs_mul, abs_two]; linarith)
    rw [abs_mul, abs_two] at this
    linarith
  have h7 : ‖1 - ζ‖ ^ 2 ≤ 121 / 4 := by
    have := norm_sub_le (1 : ℂ) ζ
    rw [norm_one] at this
    nlinarith [norm_nonneg (1 - ζ)]
  have h8 : 4 * ζ.re = (Real.exp (2 * A) - 1) * ‖1 - ζ‖ ^ 2 := by
    rw [sub_mul, ← h5, one_mul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have h9 : |ζ.re| ≤ 31 * |A| := by
    have h10 := congrArg abs h8
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖1 - ζ‖), abs_of_pos four_pos] at h10
    nlinarith [abs_nonneg A, mul_le_mul h6 h7 (sq_nonneg _) (by positivity)]
  -- the sine of the turn is small
  have h10 : |turn ζ| ≤ Real.pi / 2 * |Real.sin (turn ζ)| := by
    have h11 := (abs_turn_lt (h.trans (by norm_num)) hζ).le
    have h12 := Real.mul_le_sin (abs_nonneg (turn ζ)) h11
    have h13 : |Real.sin (turn ζ)| = Real.sin |turn ζ| := by
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])]
    rw [h13]
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h12
    linarith
  have h11 : |((1 + ζ) * (1 - ζ)).im| ≤ 279 * |A| := by
    have h12 : ((1 + ζ) * (1 - ζ)).im = -(2 * (ζ.re * ζ.im)) := by
      simp
      ring
    have h13 := Complex.abs_im_le_norm ζ
    rw [h12, abs_neg, abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg ζ.im, abs_nonneg ζ.re, abs_nonneg A,
      mul_le_mul h9 (h13.trans hζ.le) (abs_nonneg _) (by positivity)]
  have h12 : 3 / 4 ≤ ‖(1 + ζ) * (1 - ζ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have h13 : ((1 + ζ) * (1 - ζ)).re = 1 - |ζ.re| ^ 2 + ζ.im ^ 2 := by
      rw [sq_abs]
      simp
      ring
    rw [h13]
    nlinarith [abs_nonneg ζ.re, sq_nonneg ζ.im]
  refine h10.trans ?_
  rw [h2, Complex.sin_arg, abs_div, abs_of_nonneg (norm_nonneg _), ← mul_div_assoc,
    div_le_iff₀ (by linarith)]
  have h13 := Real.pi_lt_d2
  have h14 : Real.pi / 2 * |((1 + ζ) * (1 - ζ)).im| ≤ 315 / 200 * (279 * |A|) :=
    mul_le_mul (by linarith) h11 (abs_nonneg _) (by norm_num)
  nlinarith [abs_nonneg A]

end FurtherProofs.ContactClass.HalfTwist
