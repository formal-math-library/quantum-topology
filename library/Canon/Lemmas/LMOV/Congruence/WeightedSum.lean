/-
Congruences of second order for weighted sums of nearly constant families.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weighted sums of families that are constant to first order

Let `e` be an element of a commutative ring and let the families `w`, `a`, `b` be constant modulo
`e`.  Then the weighted sum of a product differs from the product of the weighted sums, both
scaled by the total weight, by a multiple of `e ^ 2`; and powers of a unit `y` with `y = 1`
modulo `e`, with exponents of sum zero, do not change such a sum modulo `e ^ 2`.  In the Hecke
algebra at a root of unity the index runs over the hooks, `w` over their traces and `a`, `b` over
the eigenvalues of central elements.

## Main results

* `WeightedSum.sq_dvd_sum_mul_sum_sub`, `WeightedSum.sq_dvd_sum_mul_sum_sub_card`.
* `WeightedSum.sq_dvd_zpow_sub`, `WeightedSum.sq_dvd_sum_mul_zpow_sub`.
-/

namespace WeightedSum

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {e : R}

/-- The total weight times the weighted sum of a product is the product of the weighted sums
modulo `e ^ 2`, when both factors are constant modulo `e`. -/
theorem sq_dvd_sum_mul_sum_sub (w a b : ι → R) (ha : ∀ i j, e ∣ a i - a j)
    (hb : ∀ i j, e ∣ b i - b j) :
    e ^ 2 ∣ (∑ i, w i) * ∑ i, w i * (a i * b i) - (∑ i, w i * a i) * ∑ i, w i * b i := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i₀⟩ := h
    choose p hp using fun i => ha i i₀
    choose q hq using fun i => hb i i₀
    refine ⟨(∑ i, w i) * ∑ i, w i * (p i * q i) - (∑ i, w i * p i) * ∑ i, w i * q i, ?_⟩
    have hab : ∀ i, w i * (a i * b i) = e ^ 2 * (w i * (p i * q i)) + b i₀ * (w i * a i) +
        a i₀ * (w i * b i) - a i₀ * b i₀ * w i := fun i => by
      linear_combination (w i * (b i - b i₀)) * hp i + (w i * e * p i) * hq i
    have ha' : ∀ i, w i * a i = e * (w i * p i) + a i₀ * w i := fun i => by
      linear_combination w i * hp i
    have hb' : ∀ i, w i * b i = e * (w i * q i) + b i₀ * w i := fun i => by
      linear_combination w i * hq i
    simp only [hab, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => ha' i, Finset.sum_congr rfl fun i _ => hb' i]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- The total weight times the sum of a family is the number of terms times the weighted sum
modulo `e ^ 2`, when the weights and the family are constant modulo `e`. -/
theorem sq_dvd_sum_mul_sum_sub_card (w a : ι → R) (hw : ∀ i j, e ∣ w i - w j)
    (ha : ∀ i j, e ∣ a i - a j) :
    e ^ 2 ∣ (∑ i, w i) * ∑ i, a i - (Fintype.card ι : R) * ∑ i, w i * a i := by
  have h := sq_dvd_sum_mul_sum_sub (fun _ => (1 : R)) w a hw ha
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rwa [← neg_sub, dvd_neg]

/-- The powers of a unit `y` that is `1` modulo `e` are linear in the exponent modulo `e ^ 2`. -/
theorem sq_dvd_zpow_sub (y : Rˣ) (hy : e ∣ (y : R) - 1) (m : ℤ) :
    e ^ 2 ∣ ((y ^ m : Rˣ) : R) - 1 - (m : R) * ((y : R) - 1) := by
  obtain ⟨d, hd⟩ := hy
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (y : R) + (k : R) * d * d, ?_⟩
    rw [zpow_add, zpow_one, Units.val_mul, Int.cast_add, Int.cast_one]
    rw [Int.cast_natCast] at hq ⊢
    linear_combination (y : R) * hq + ((k : R) * ((y : R) - 1 + e * d)) * hd
  | pred k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(q + d * d * (1 + (k : R))) * ((y⁻¹ : Rˣ) : R), ?_⟩
    rw [zpow_sub, zpow_one, Units.val_mul, Int.cast_sub, Int.cast_one]
    rw [Int.cast_neg, Int.cast_natCast] at hq ⊢
    have h1 : (y : R) * ((y⁻¹ : Rˣ) : R) = 1 := by simp
    linear_combination ((y⁻¹ : Rˣ) : R) * hq +
      (((y⁻¹ : Rˣ) : R) * (1 + (k : R)) * ((y : R) - 1 + e * d)) * hd +
      ((2 + (k : R)) - (1 + (k : R)) * (y : R)) * h1

/-- Powers of a unit `y` that is `1` modulo `e`, with exponents of sum zero, do not change a sum
of a family that is constant modulo `e`, modulo `e ^ 2`. -/
theorem sq_dvd_sum_mul_zpow_sub (y : Rˣ) (hy : e ∣ (y : R) - 1) (m : ι → ℤ) (hm : ∑ i, m i = 0)
    (a : ι → R) (ha : ∀ i j, e ∣ a i - a j) :
    e ^ 2 ∣ ∑ i, a i * ((y ^ m i : Rˣ) : R) - ∑ i, a i := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i₀⟩ := h
    choose p hp using fun i => ha i i₀
    choose q hq using fun i => sq_dvd_zpow_sub y hy (m i)
    obtain ⟨d, hd⟩ := hy
    have hm' : ∑ i, (m i : R) = 0 := by rw [← Int.cast_sum, hm, Int.cast_zero]
    refine ⟨∑ i, (a i * q i + d * ((m i : R) * p i)), ?_⟩
    have h : ∀ i, a i * ((y ^ m i : Rˣ) : R) =
        a i + e ^ 2 * (a i * q i + d * ((m i : R) * p i)) + a i₀ * e * d * (m i : R) := fun i => by
      linear_combination a i * hq i + (a i * (m i : R)) * hd + ((m i : R) * e * d) * hp i
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hm', mul_zero, add_zero]
    ring

end WeightedSum
