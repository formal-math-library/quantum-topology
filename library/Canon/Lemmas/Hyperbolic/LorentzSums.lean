import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inequalities between sums for time-like unit vectors

A time-like unit vector of Minkowski space with positive time coordinate is a pair of a positive
real number `a` and a family `f` of real numbers with `a² = 1 + ∑ f i²`.  This file proves, on the
level of such sums, the reversed Cauchy–Schwarz inequality `1 + ∑ f i g i ≤ a b` for two such
vectors, with its case of equality, and that the Lorentz form is positive definite on the
orthogonal complement of such a vector.
-/

namespace Finset

variable {ι : Type*} (s : Finset ι) (f g : ι → ℝ)

/-- Twice a sum of products is at most the sum of the two sums of squares. -/
theorem two_mul_sum_mul_le_sum_add_sum :
    2 * ∑ i ∈ s, f i * g i ≤ ∑ i ∈ s, f i * f i + ∑ i ∈ s, g i * g i := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (f i - g i)]

/-- The Cauchy–Schwarz inequality for sums, written with products. -/
theorem sum_mul_mul_self_le :
    (∑ i ∈ s, f i * g i) * ∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, f i * f i) * ∑ i ∈ s, g i * g i := by
  have h := sum_mul_sq_le_sq_mul_sq s f g
  simpa only [sq] using h

variable {s f g} {a b c : ℝ}

/-- The reversed Cauchy–Schwarz inequality: if `a, b > 0`, `a² = 1 + ∑ f i²` and
`b² = 1 + ∑ g i²`, then `1 + ∑ f i g i ≤ a b`. -/
theorem one_add_sum_mul_le_mul (ha : 0 < a) (hb : 0 < b) (hf : a * a = 1 + ∑ i ∈ s, f i * f i)
    (hg : b * b = 1 + ∑ i ∈ s, g i * g i) : 1 + ∑ i ∈ s, f i * g i ≤ a * b := by
  have h1 := two_mul_sum_mul_le_sum_add_sum s f g
  have h2 := sum_mul_mul_self_le s f g
  have e : (a * b) ^ 2 = (1 + ∑ i ∈ s, f i * f i) * (1 + ∑ i ∈ s, g i * g i) := by
    rw [← hf, ← hg]
    ring
  have hsq : (1 + ∑ i ∈ s, f i * g i) ^ 2 ≤ (a * b) ^ 2 := by
    rw [e]
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg ha.le hb.le)).2

/-- The case of equality in the reversed Cauchy–Schwarz inequality: the two vectors are equal. -/
theorem eq_of_one_add_sum_mul_eq_mul (ha : 0 < a) (hb : 0 < b)
    (hf : a * a = 1 + ∑ i ∈ s, f i * f i) (hg : b * b = 1 + ∑ i ∈ s, g i * g i)
    (h : 1 + ∑ i ∈ s, f i * g i = a * b) : a = b ∧ ∀ i ∈ s, f i = g i := by
  have h1 := two_mul_sum_mul_le_sum_add_sum s f g
  have h2 := sum_mul_mul_self_le s f g
  have e : (a * b) ^ 2 = (1 + ∑ i ∈ s, f i * f i) * (1 + ∑ i ∈ s, g i * g i) := by
    rw [← hf, ← hg]
    ring
  rw [← h] at e
  have h3 : ∑ i ∈ s, f i * f i + ∑ i ∈ s, g i * g i - 2 * ∑ i ∈ s, f i * g i = 0 := by
    nlinarith
  have h4 : ∑ i ∈ s, (f i - g i) ^ 2 = 0 := by
    rw [← h3, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h5 : ∀ i ∈ s, f i = g i := fun i hi =>
    sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4 i hi))
  refine ⟨?_, h5⟩
  have h6 : ∑ i ∈ s, f i * f i = ∑ i ∈ s, g i * g i :=
    sum_congr rfl fun i hi => by rw [h5 i hi]
  have h7 : (a - b) * (a + b) = 0 := by
    rw [h6] at hf
    linarith
  rcases mul_eq_zero.1 h7 with h8 | h8
  · linarith
  · linarith

/-- The Lorentz form is positive semi-definite on the orthogonal complement of a time-like unit
vector: if `a > 0`, `a² = 1 + ∑ f i²` and `a c = ∑ f i g i`, then `∑ g i² ≤ a² (∑ g i² - c²)`. -/
theorem sum_mul_self_le_mul_sub (hf : a * a = 1 + ∑ i ∈ s, f i * f i)
    (h : a * c = ∑ i ∈ s, f i * g i) :
    ∑ i ∈ s, g i * g i ≤ a * a * (∑ i ∈ s, g i * g i - c * c) := by
  have h2 := sum_mul_mul_self_le s f g
  rw [← h] at h2
  have e : ∑ i ∈ s, f i * f i = a * a - 1 := by linarith
  rw [e] at h2
  nlinarith

end Finset
