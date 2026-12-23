/-
The points of a strip between the two strands of a screw.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ScrewCurve
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The strip between the strands of a screw

On the page of a half-twisted book there is a strip from one strand of the screw to the other.  In
the tubes `screwCoord` of both strands it is straight.

## Main definitions

* `FurtherProofs.ContactClass.chordPoint`: the points of the strip.

## Main results

* `FurtherProofs.ContactClass.screwCoord_eq_chordPoint`: the strip is straight in the tubes.
* `FurtherProofs.ContactClass.exp_mul_chordPoint`: the strip lies on the page.
* `FurtherProofs.ContactClass.eq_of_chordPoint_eq`: the strip is embedded.
-/

open Set Function Filter
open scoped Topology Real ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The sum of two numbers with the arguments `y / 2` and `- y / 2`. -/
def chordSum (p q y : ℝ) : ℂ :=
  p * Complex.exp ((y / 2 : ℝ) * Complex.I) + q * Complex.exp ((-(y / 2) : ℝ) * Complex.I)

/-- The point of a screw with the heights `y` and `- y` over the two strands and with the ratio
`p : q` of the distances from them. -/
def chordPoint (p q y : ℝ) : ℝ × ℂ :=
  (2 * (chordSum p q y).arg, chordSum p (-q) y / chordSum p q y)

variable {p q y : ℝ}

theorem re_chordSum (p q y : ℝ) : (chordSum p q y).re = (p + q) * Real.cos (y / 2) := by
  rw [chordSum, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, add_mul]

theorem im_chordSum (p q y : ℝ) : (chordSum p q y).im = (p - q) * Real.sin (y / 2) := by
  rw [chordSum, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, sub_mul]
  ring

/-- The cosine of half a small height. -/
theorem le_cos_half (hy : |y| ≤ 1) : 7 / 8 ≤ Real.cos (y / 2) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := y / 2)
  have h1 : y ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg y) hy
  nlinarith

theorem re_chordSum_pos (hy : |y| ≤ 1) (h : 0 < p + q) : 0 < (chordSum p q y).re := by
  rw [re_chordSum]
  exact mul_pos h (lt_of_lt_of_le (by norm_num) (le_cos_half hy))

theorem chordSum_ne_zero (hy : |y| ≤ 1) (h : 0 < p + q) : chordSum p q y ≠ 0 := fun h0 => by
  have := re_chordSum_pos hy h
  rw [h0, Complex.zero_re] at this
  exact this.false

/-- The reflection of the strip. -/
theorem chordSum_neg (p q y : ℝ) : chordSum q p (-y) = chordSum p q y := by
  rw [chordSum, chordSum, neg_div, neg_neg, add_comm]

/-- The reflection of the strip. -/
theorem chordPoint_neg (p q y : ℝ) :
    chordPoint q p (-y) = ((chordPoint p q y).1, -(chordPoint p q y).2) := by
  have h : chordSum q (-p) (-y) = -chordSum p (-q) y := by
    rw [chordSum, chordSum, neg_div, neg_neg]
    push_cast
    ring
  rw [chordPoint, chordPoint, chordSum_neg, h, neg_div]

/-- The disc coordinates of the strip are not close to one. -/
theorem re_one_sub_pos (hy : |y| ≤ 1) (hq : 0 ≤ q) :
    0 < (1 - Complex.exp (-(y * Complex.I)) * ((-q : ℝ) : ℂ)).re := by
  have hpi := Real.pi_gt_three
  have hy' := abs_le.1 hy
  have hcos : 0 ≤ Real.cos (-y) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [mul_comm, ← neg_mul, ← Complex.ofReal_neg, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.one_re]
  have := mul_nonneg hq hcos
  linarith

/-- **The strip is straight in the tube of the strand `1`.** -/
theorem screwCoord_eq_chordPoint (hy : |y| ≤ 1) (hp : 0 < p) (hq : 0 ≤ q) :
    screwCoord 1 (y, ((-(q / p) : ℝ) : ℂ)) = chordPoint p q y := by
  have hpi := Real.pi_gt_three
  have hy' := abs_le.1 hy
  set ξ := Complex.exp (-(y * Complex.I)) * ((-(q / p) : ℝ) : ℂ) with hξ
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  have he : Complex.exp ((-(y / 2) : ℝ) * Complex.I) =
      Complex.exp ((y / 2 : ℝ) * Complex.I) * Complex.exp (-(y * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : chordSum p q y = p * (Complex.exp ((y / 2 : ℝ) * Complex.I) * (1 - ξ)) := by
    rw [chordSum, he, hξ]
    push_cast
    field_simp
    ring
  have h2 : chordSum p (-q) y = p * (Complex.exp ((y / 2 : ℝ) * Complex.I) * (1 + ξ)) := by
    rw [chordSum, he, hξ]
    push_cast
    field_simp
  have hre : 0 < (1 - ξ).re := re_one_sub_pos hy (div_nonneg hq hp.le)
  have h0 : 1 - ξ ≠ 0 := fun h => by simp [h] at hre
  have harg : (chordSum p q y).arg = y / 2 + (1 - ξ).arg := by
    have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    have h4 : (Complex.exp ((y / 2 : ℝ) * Complex.I)).arg = y / 2 := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith
    rw [h1, Complex.arg_real_mul _ hp,
      (Complex.arg_mul_eq_add_arg_iff (Complex.exp_ne_zero _) h0).2, h4]
    rw [h4]
    constructor <;> linarith
  refine Prod.ext ?_ ?_
  · show y + 2 * (1 - ξ).arg = 2 * (chordSum p q y).arg
    rw [harg]
    ring
  · show ((1 : ℝ) : ℂ) * strandPoint ξ = chordSum p (-q) y / chordSum p q y
    rw [h1, h2, mul_div_mul_left _ _ hp', mul_div_mul_left _ _ (Complex.exp_ne_zero _), strandPoint,
      Complex.ofReal_one, one_mul]

/-- The tubes of the two strands are mirror images. -/
theorem screwCoord_neg_one (q : ℝ × ℂ) :
    screwCoord (-1) q = ((screwCoord 1 q).1, -(screwCoord 1 q).2) := by
  simp [screwCoord]

/-- **The strip lies on the page.** -/
theorem exp_mul_chordPoint (hy : |y| ≤ 1) (h : 0 < p + q) :
    Complex.exp ((chordPoint p q y).1 * Complex.I) * ((chordPoint p q y).2 ^ 2 - 1) =
      ((-(4 * (p * q) / ‖chordSum p q y‖ ^ 2) : ℝ) : ℂ) := by
  have h0 := chordSum_ne_zero hy h
  have hn : ((‖chordSum p q y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  have h1 : Complex.exp (((2 * (chordSum p q y).arg : ℝ) : ℂ) * Complex.I) =
      (chordSum p q y / ‖chordSum p q y‖) ^ 2 := by
    have h2 := Complex.norm_mul_exp_arg_mul_I (chordSum p q y)
    rw [show ((2 * (chordSum p q y).arg : ℝ) : ℂ) * Complex.I =
      (2 : ℕ) * ((chordSum p q y).arg * Complex.I) by push_cast; ring, Complex.exp_nat_mul]
    congr 1
    rw [eq_div_iff hn, mul_comm]
    exact h2
  have h2 : chordSum p (-q) y ^ 2 - chordSum p q y ^ 2 = -(4 * (p * q)) := by
    have h3 : Complex.exp ((y / 2 : ℝ) * Complex.I) * Complex.exp ((-(y / 2) : ℝ) * Complex.I) =
        1 := by
      rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel, Complex.exp_zero]
    rw [chordSum, chordSum]
    push_cast at h3 ⊢
    linear_combination (-4 * (p : ℂ) * q) * h3
  show Complex.exp (((2 * (chordSum p q y).arg : ℝ) : ℂ) * Complex.I) *
    ((chordSum p (-q) y / chordSum p q y) ^ 2 - 1) = _
  rw [h1, div_pow, div_pow, div_sub_one (pow_ne_zero 2 h0), h2]
  push_cast
  field_simp

/-- The times on the strip are small. -/
theorem abs_fst_chordPoint_le (hy : |y| ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p + q) :
    |(chordPoint p q y).1| ≤ |y| := by
  have hpi := Real.pi_gt_three
  have h0 : 0 < ‖chordSum p q y‖ := norm_pos_iff.2 (chordSum_ne_zero hy h)
  have hy2 : |y / 2| = |y| / 2 := by rw [abs_div, abs_two]
  have hsin : |Real.sin (y / 2)| = Real.sin (|y| / 2) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [hy2]; linarith), hy2]
  have h1 : |p - q| ≤ ‖chordSum p q y‖ := by
    have h2 := abs_norm_sub_norm_le (p * Complex.exp ((y / 2 : ℝ) * Complex.I))
      (-(q * Complex.exp ((-(y / 2) : ℝ) * Complex.I)))
    rwa [norm_neg, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp,
      Real.norm_of_nonneg hq, sub_neg_eq_add] at h2
  have h2 : |(chordSum p q y).im / ‖chordSum p q y‖| ≤ Real.sin (|y| / 2) := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, im_chordSum, abs_mul, hsin, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (hsin ▸ abs_nonneg _)
  have h3 : |(chordSum p q y).arg| ≤ |y| / 2 := by
    have h4 := abs_nonneg y
    rw [Complex.arg_of_re_nonneg (re_chordSum_pos hy h).le, abs_le]
    constructor
    · rw [Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩, Real.sin_neg]
      exact (abs_le.1 h2).1
    · rw [Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩]
      exact (abs_le.1 h2).2
  show |2 * (chordSum p q y).arg| ≤ |y|
  rw [abs_mul, abs_two]
  linarith

/-- The strip is close to the segment between the strands. -/
theorem norm_chordPoint_sq_sub_one_lt (hy : |y| ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p + q) :
    ‖(chordPoint p q y).2 ^ 2 - 1‖ < 2 := by
  have h0 : 0 < ‖chordSum p q y‖ := norm_pos_iff.2 (chordSum_ne_zero hy h)
  have h1 := congrArg norm (exp_mul_chordPoint hy h)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, norm_neg,
    Real.norm_of_nonneg (by positivity)] at h1
  have h2 : 7 / 8 * (p + q) ≤ ‖chordSum p q y‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [re_chordSum, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_cos_half hy) h.le
  rw [h1, div_lt_iff₀ (pow_pos h0 2)]
  nlinarith [sq_nonneg (p - q), mul_pos h h, mul_self_le_mul_self (by positivity) h2]

/-- At the strand `1` the height is the time. -/
theorem fst_chordPoint_zero (hy : |y| ≤ 1) (hp : 0 < p) : (chordPoint p 0 y).1 = y := by
  have hpi := Real.pi_gt_three
  have hy' := abs_le.1 hy
  have h1 : chordSum p 0 y = p * Complex.exp ((y / 2 : ℝ) * Complex.I) := by
    rw [chordSum, Complex.ofReal_zero, zero_mul, add_zero]
  show 2 * (chordSum p 0 y).arg = y
  rw [h1, Complex.arg_real_mul _ hp, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
  ring

/-- The strip crosses the middle plane where the two distances are the same. -/
theorem re_snd_chordPoint (p q y : ℝ) :
    (chordPoint p q y).2.re = (p ^ 2 - q ^ 2) / ‖chordSum p q y‖ ^ 2 := by
  show (chordSum p (-q) y / chordSum p q y).re = _
  rw [Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq, re_chordSum, re_chordSum, im_chordSum,
    im_chordSum]
  congr 1
  linear_combination (p ^ 2 - q ^ 2) * Real.sin_sq_add_cos_sq (y / 2)

/-- The middle line of the strip. -/
theorem chordPoint_self (hy : |y| ≤ 1) (hp : 0 < p) :
    chordPoint p p y = (0, (Real.tan (y / 2) : ℝ) * Complex.I) := by
  have h1 : chordSum p p y = ((2 * p * Real.cos (y / 2) : ℝ) : ℂ) := by
    refine Complex.ext ?_ ?_
    · rw [re_chordSum, Complex.ofReal_re]
      ring
    · rw [im_chordSum, Complex.ofReal_im, sub_self, zero_mul]
  have h2 : chordSum p (-p) y = ((2 * p * Real.sin (y / 2) : ℝ) : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_
    · rw [re_chordSum, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_neg_cancel, zero_mul]
    · rw [im_chordSum, Complex.im_ofReal_mul, Complex.I_im]
      ring
  have h3 : 0 < Real.cos (y / 2) := lt_of_lt_of_le (by norm_num) (le_cos_half hy)
  rw [chordPoint, h1, h2, Complex.arg_ofReal_of_nonneg (by positivity), mul_zero,
    Real.tan_eq_sin_div_cos, mul_div_right_comm, ← Complex.ofReal_div,
    mul_div_mul_left _ _ (mul_pos two_pos hp).ne']

/-- **The strip is embedded.** -/
theorem eq_of_chordPoint_eq {p' q' y' : ℝ} (hy : |y| ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < p + q) (hy' : |y'| ≤ 1) (hp' : 0 ≤ p') (hq' : 0 ≤ q') (h' : 0 < p' + q')
    (he : chordPoint p q y = chordPoint p' q' y') : y = y' ∧ p * q' = q * p' := by
  have hpi := Real.pi_gt_three
  obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
  have h1 : (p : ℂ) * q' * Complex.exp ((y : ℝ) * Complex.I) =
      q * p' * Complex.exp ((y' : ℝ) * Complex.I) := by
    have h2 : chordSum p (-q) y * chordSum p' q' y' = chordSum p' (-q') y' * chordSum p q y :=
      (div_eq_div_iff (chordSum_ne_zero hy h) (chordSum_ne_zero hy' h')).1 he2
    have h3 : ∀ u : ℝ, Complex.exp ((-(u / 2) : ℝ) * Complex.I) =
        (Complex.exp ((u / 2 : ℝ) * Complex.I))⁻¹ := fun u => by
      rw [← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
    have h4 : ∀ u : ℝ, Complex.exp ((u : ℝ) * Complex.I) =
        Complex.exp ((u / 2 : ℝ) * Complex.I) ^ 2 := fun u => by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h5 := Complex.exp_ne_zero ((y / 2 : ℝ) * Complex.I)
    have h6 := Complex.exp_ne_zero ((y' / 2 : ℝ) * Complex.I)
    rw [chordSum, chordSum, chordSum, chordSum, h3, h3] at h2
    rw [h4 y, h4 y']
    set E := Complex.exp ((y / 2 : ℝ) * Complex.I)
    set E' := Complex.exp ((y' / 2 : ℝ) * Complex.I)
    push_cast at h2
    field_simp at h2
    linear_combination (1 / 2 : ℂ) * h2
  have h2 : p * q' = q * p' := by
    have := congrArg norm h1
    simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hp, Real.norm_of_nonneg hq, Real.norm_of_nonneg hp',
      Real.norm_of_nonneg hq'] using this
  refine ⟨?_, h2⟩
  rcases eq_or_ne (p * q') 0 with h3 | h3
  · rcases mul_eq_zero.1 h3 with rfl | rfl
    · have hq0 : 0 < q := by linarith
      obtain rfl : p' = 0 := (mul_eq_zero.1 (h2.symm.trans h3)).resolve_left hq0.ne'
      have hfst : ∀ {r u : ℝ}, 0 < r → |u| ≤ 1 → (chordPoint 0 r u).1 = -u := fun {r u} hr hu => by
        rw [← fst_chordPoint_zero (p := r) (y := -u) (by rwa [abs_neg]) hr, chordPoint_neg]
      rw [hfst hq0 hy, hfst (by linarith) hy'] at he1
      linarith
    · have hp0 : 0 < p' := by linarith
      obtain rfl : q = 0 := (mul_eq_zero.1 (h2.symm.trans h3)).resolve_right hp0.ne'
      rwa [fst_chordPoint_zero hy (by linarith), fst_chordPoint_zero hy' hp0] at he1
  · have h4 : (p : ℂ) * q' = q * p' := by exact_mod_cast h2
    have h5 : (p : ℂ) * q' ≠ 0 := by exact_mod_cast h3
    rw [← h4] at h1
    have h6 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := (y : ℂ) * Complex.I)
      (y := (y' : ℂ) * Complex.I) ?_ ?_ ?_ ?_ (mul_left_cancel₀ h5 h1)
    · exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h6
    all_goals
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      linarith [abs_le.1 hy, abs_le.1 hy']

end FurtherProofs.ContactClass
