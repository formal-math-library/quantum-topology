import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Trigonometric sums of the Poincaré sphere

The torsion and the spectral flow of the two irreducible flat connections of the Poincaré sphere
`Σ(2, 3, 5)`, with the triples `(1, 1, 1)` and `(1, 1, 3)`, are given by products of sines and by
sums of products of cotangents, which are evaluated here.
-/

namespace Published2.Seifert

open Real

/-- The factors that the fibres of order two and three contribute to the root of the torsion. -/
private theorem abs_sin_poincare :
    |sin (π * 30 / 2 ^ 2)| = 1 ∧ |sin (π * 30 / 3 ^ 2)| = √3 / 2 := by
  constructor
  · rw [show π * (30 : ℝ) / 2 ^ 2 = π / 2 + (7 : ℕ) * π by ring, sin_add_nat_mul_pi]
    simp
  · rw [show π * (30 : ℝ) / 3 ^ 2 = π / 3 + (3 : ℕ) * π by ring, sin_add_nat_mul_pi,
      sin_pi_div_three, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]

/-- The product of sines in the root of the torsion of the first flat connection. -/
theorem prod_abs_sin_poincare :
    |sin (π * 30 / 2 ^ 2)| * |sin (π * 30 / 3 ^ 2)| * |sin (π * 30 / 5 ^ 2)| =
      √3 / 2 * sin (π / 5) := by
  rw [abs_sin_poincare.1, abs_sin_poincare.2, one_mul,
    show π * (30 : ℝ) / 5 ^ 2 = π / 5 + (1 : ℕ) * π by ring, sin_add_nat_mul_pi, abs_mul,
    abs_neg_one_pow, one_mul, abs_of_nonneg]
  exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])

/-- The product of sines in the root of the torsion of the second flat connection. -/
theorem prod_abs_sin_poincare_snd :
    |sin (π * 30 / 2 ^ 2)| * |sin (π * 30 / 3 ^ 2)| * |sin (π * 30 * 3 / 5 ^ 2)| =
      √3 / 2 * sin (2 * π / 5) := by
  rw [abs_sin_poincare.1, abs_sin_poincare.2, one_mul,
    show π * (30 : ℝ) * 3 / 5 ^ 2 = (4 : ℕ) * π - 2 * π / 5 by push_cast; ring,
    sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg]
  exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])

/-- The contribution of a fibre of order `n` to the spectral flow, when the quotient of the two
sines is known. -/
private theorem sum_cot_eq {n a : ℕ} {e : ℝ} (ha : (30 : ℝ) / n ^ 2 = 1 / n + a) {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, sin (k * e * π / n) ^ 2 = (f k * sin (k * π / n)) ^ 2) :
    ∑ k ∈ Finset.Ico 1 n, cot (k * 30 * π / n ^ 2) * cot (k * π / n) * sin (k * e * π / n) ^ 2 =
      ∑ k ∈ Finset.Ico 1 n, (f k * cos (k * π / n)) ^ 2 := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk, hn⟩ := Finset.mem_Ico.mp hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hk).trans hn
  have hs : sin (k * π / n) ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hn', mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hn) pi_pos
  rw [show k * 30 * π / (n : ℝ) ^ 2 = k * π / n + (k * a : ℕ) * π by
      push_cast; linear_combination k * π * ha,
    hf, cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_add_nat_mul_pi, sin_add_nat_mul_pi,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  field_simp

/-- The quotient of the two sines, for a number `e` that is `-1` modulo `n`. -/
private theorem sin_sq_eq {n b : ℕ} {e : ℝ} (hb : e / n = b - 1 / n) (k : ℕ) :
    sin (k * e * π / n) ^ 2 = (1 * sin (k * π / n)) ^ 2 := by
  rw [show k * e * π / (n : ℝ) = (k * b : ℕ) * π - k * π / n by
      push_cast; linear_combination k * π * hb, sin_nat_mul_pi_sub, neg_sq, mul_pow, ← pow_mul,
    mul_comm (k * b) 2, pow_mul, neg_one_sq, one_pow, one_mul, one_mul]

private theorem cos_fifths : cos (2 * π / 5) = (√5 - 1) / 4 ∧ cos (3 * π / 5) = -((√5 - 1) / 4) ∧
    cos (4 * π / 5) = -((1 + √5) / 4) := by
  have h : cos (2 * π / 5) = (√5 - 1) / 4 := by
    rw [mul_div_assoc, cos_two_mul, cos_pi_div_five]
    ring_nf
    rw [sq_sqrt (by norm_num)]
    ring
  refine ⟨h, ?_, ?_⟩
  · rw [show 3 * π / 5 = π - 2 * π / 5 by ring, cos_pi_sub, h]
  · rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, cos_pi_div_five]

private theorem cos_two_thirds : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

/-- The sum of products of cotangents in the spectral flow of the first flat connection. -/
theorem sum_cot_poincare : ∑ p ∈ ({2, 3, 5} : Finset ℕ), 2 / (p : ℝ) * ∑ k ∈ Finset.Ico 1 p,
    cot (k * 30 * π / p ^ 2) * cot (k * π / p) * sin (k * 59 * π / p) ^ 2 = 14 / 15 := by
  obtain ⟨h₂, h₃, h₄⟩ := cos_fifths
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    sum_cot_eq (a := 7) (e := 59) (by norm_num) (sin_sq_eq (b := 30) (by norm_num)),
    sum_cot_eq (a := 3) (e := 59) (by norm_num) (sin_sq_eq (b := 20) (by norm_num)),
    sum_cot_eq (a := 1) (e := 59) (by norm_num) (sin_sq_eq (b := 12) (by norm_num))]
  simp [Finset.sum_Ico_succ_top, cos_two_thirds, h₂, h₃, h₄]
  ring_nf
  rw [sq_sqrt (by norm_num)]
  norm_num

/-- The sum of products of cotangents in the spectral flow of the second flat connection. -/
theorem sum_cot_poincare_snd : ∑ p ∈ ({2, 3, 5} : Finset ℕ), 2 / (p : ℝ) * ∑ k ∈ Finset.Ico 1 p,
    cot (k * 30 * π / p ^ 2) * cot (k * π / p) * sin (k * 47 * π / p) ^ 2 = 26 / 15 := by
  obtain ⟨h₂, h₃, h₄⟩ := cos_fifths
  have h (k : ℕ) : sin (k * 47 * π / (5 : ℕ)) ^ 2 =
      (2 * cos (k * π / (5 : ℕ)) * sin (k * π / (5 : ℕ))) ^ 2 := by
    rw [show (k * 47 * π / (5 : ℕ) : ℝ) = 2 * (k * π / (5 : ℕ)) + (k * 9 : ℕ) * π by
        push_cast; ring, sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm (k * 9) 2, pow_mul,
      neg_one_sq, one_pow, one_mul, sin_two_mul]
    ring
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    sum_cot_eq (a := 7) (e := 47) (by norm_num) (sin_sq_eq (b := 24) (by norm_num)),
    sum_cot_eq (a := 3) (e := 47) (by norm_num) (sin_sq_eq (b := 16) (by norm_num)),
    sum_cot_eq (a := 1) (e := 47) (by norm_num) h]
  simp [Finset.sum_Ico_succ_top, cos_two_thirds, h₂, h₃, h₄]
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  linear_combination (1 / 40 * (√5 ^ 2 + 5) + 3 / 20) * h5

end Published2.Seifert
