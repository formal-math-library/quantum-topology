import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian binomial coefficients and Gauss's alternating sum
-/

namespace GaussBinomial

open Finset

variable {R : Type*} [CommRing R]

/-- The Gaussian binomial coefficient `[n choose k]_q` in a commutative ring, defined by the
`q`-Pascal rule `[n+1, k+1] = [n, k] + q^(k+1) [n, k+1]`. -/
def coeff (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => coeff q n k + q ^ (k + 1) * coeff q n (k + 1)

/-- `[n choose 0]_q = 1`. -/
theorem coeff_zero_right (q : R) (n : ℕ) : coeff q n 0 = 1 := by
  cases n <;> rfl

attribute [local simp] coeff_zero_right

/-- `[0 choose k+1]_q = 0`. -/
theorem coeff_zero_succ (q : R) (k : ℕ) : coeff q 0 (k + 1) = 0 := rfl

attribute [local simp] coeff_zero_succ

/-- The `q`-Pascal rule that defines the Gaussian binomial coefficients. -/
theorem coeff_succ_succ (q : R) (n k : ℕ) :
    coeff q (n + 1) (k + 1) = coeff q n k + q ^ (k + 1) * coeff q n (k + 1) := rfl

/-- `[n choose k]_q = 0` for `n < k`. -/
theorem coeff_eq_zero_of_lt (q : R) : ∀ {n k : ℕ}, n < k → coeff q n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    rw [coeff_succ_succ, coeff_eq_zero_of_lt q h1, coeff_eq_zero_of_lt q (Nat.lt_succ_of_lt h1)]
    simp

/-- `[n choose n]_q = 1`. -/
theorem coeff_self (q : R) : ∀ n : ℕ, coeff q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [coeff_succ_succ, coeff_self q n, coeff_eq_zero_of_lt q (Nat.lt_succ_self n)]
    simp

attribute [local simp] coeff_self

/-- The second `q`-Pascal rule, `[n+1, k+1] = q^(n-k) [n, k] + [n, k+1]` for `k ≤ n`. -/
theorem coeff_succ_succ' (q : R) (n : ℕ) : ∀ k : ℕ, k ≤ n →
    coeff q (n + 1) (k + 1) = q ^ (n - k) * coeff q n k + coeff q n (k + 1) := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      have e1 : coeff q (m + 1 + 1) 1 = 1 + q * coeff q (m + 1) 1 := by
        have := coeff_succ_succ q (m + 1) 0
        simpa using this
      have e2 : coeff q (m + 1) 1 = 1 + q * coeff q m 1 := by
        have := coeff_succ_succ q m 0
        simpa using this
      have e3 : coeff q (m + 1) 1 = q ^ m + coeff q m 1 := by
        have := ih 0 (Nat.zero_le m)
        simpa using this
      simp only [zero_add, Nat.sub_zero, coeff_zero_right, mul_one]
      rw [e1]
      linear_combination (-1 : R) * e2 + q * e3
    | succ j =>
      have hj : j ≤ m := Nat.le_of_succ_le_succ hk
      have ea : coeff q (m + 1 + 1) (j + 1 + 1)
          = coeff q (m + 1) (j + 1) + q ^ (j + 1 + 1) * coeff q (m + 1) (j + 1 + 1) :=
        coeff_succ_succ q (m + 1) (j + 1)
      have eb : coeff q (m + 1) (j + 1) = coeff q m j + q ^ (j + 1) * coeff q m (j + 1) :=
        coeff_succ_succ q m j
      have ec : coeff q (m + 1) (j + 1 + 1)
          = coeff q m (j + 1) + q ^ (j + 1 + 1) * coeff q m (j + 1 + 1) :=
        coeff_succ_succ q m (j + 1)
      have i2 : coeff q (m + 1) (j + 1) = q ^ (m - j) * coeff q m j + coeff q m (j + 1) :=
        ih j hj
      rw [show m + 1 - (j + 1) = m - j by omega]
      rcases Nat.lt_or_ge j m with hlt | hge
      · have i1 : coeff q (m + 1) (j + 1 + 1)
            = q ^ (m - (j + 1)) * coeff q m (j + 1) + coeff q m (j + 1 + 1) :=
          ih (j + 1) hlt
        obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - (j + 1), by omega⟩
        rw [show j + 1 + d - (j + 1) = d by omega] at i1
        rw [show j + 1 + d - j = d + 1 by omega] at i2 ⊢
        linear_combination ea + i2 + q ^ (j + 1 + 1) * i1 - q ^ (d + 1) * eb - ec
      · obtain rfl : j = m := le_antisymm hj hge
        have z1 : coeff q j (j + 1) = 0 := coeff_eq_zero_of_lt q (by omega)
        have z2 : coeff q (j + 1) (j + 1 + 1) = 0 := coeff_eq_zero_of_lt q (by omega)
        rw [coeff_self, coeff_self, z2]
        simp

/-- The ratio rule `(1 - q^(k+1)) [n, k+1] = (1 - q^(n-k)) [n, k]` (with truncated subtraction,
so both sides vanish for `n ≤ k`). -/
theorem one_sub_pow_mul_coeff_succ (q : R) (n k : ℕ) :
    (1 - q ^ (k + 1)) * coeff q n (k + 1) = (1 - q ^ (n - k)) * coeff q n k := by
  rcases Nat.lt_or_ge n k with hlt | hge
  · rw [coeff_eq_zero_of_lt q (Nat.lt_succ_of_lt hlt), coeff_eq_zero_of_lt q hlt]
    simp
  · linear_combination coeff_succ_succ q n k - coeff_succ_succ' q n k hge

/-- The absorption rule `(1 - q^(k+1)) [n+1, k+1] = (1 - q^(n+1)) [n, k]`. -/
theorem one_sub_pow_mul_coeff_succ_succ (q : R) (n k : ℕ) :
    (1 - q ^ (k + 1)) * coeff q (n + 1) (k + 1) = (1 - q ^ (n + 1)) * coeff q n k := by
  rcases Nat.lt_or_ge n k with hlt | hge
  · rw [coeff_eq_zero_of_lt q (Nat.succ_lt_succ hlt), coeff_eq_zero_of_lt q hlt]
    simp
  · have h1 := coeff_succ_succ q n k
    have h2 := one_sub_pow_mul_coeff_succ q n k
    have h3 : q ^ (n + 1) = q ^ (k + 1) * q ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    rw [h3]
    linear_combination (1 - q ^ (k + 1)) * h1 + q ^ (k + 1) * h2

/-- Gauss's alternating sum `∑_{k ≤ m} (-1)^k [m choose k]_q`. -/
def altSum (q : R) (m : ℕ) : R :=
  ∑ k ∈ range (m + 1), (-1) ^ k * coeff q m k

/-- The alternating sum for `m = 0` is `1`. -/
theorem altSum_zero (q : R) : altSum q 0 = 1 := by
  simp [altSum]

attribute [local simp] altSum_zero

/-- The alternating sum for `m = 1` is `0`. -/
theorem altSum_one (q : R) : altSum q 1 = 0 := by
  simp [altSum, sum_range_succ]

attribute [local simp] altSum_one

/-- First step of Gauss's recursion: `f(m+1) = - ∑_{j ≤ m} (-1)^j (1 - q^j) [m choose j]_q`. -/
theorem altSum_succ (q : R) (m : ℕ) :
    altSum q (m + 1) = -∑ j ∈ range (m + 1), (-1) ^ j * ((1 - q ^ j) * coeff q m j) := by
  have key : ∑ k ∈ range (m + 1), (-1 : R) ^ (k + 1) * (q ^ (k + 1) * coeff q m (k + 1)) + 1
      = ∑ j ∈ range (m + 1), (-1 : R) ^ j * (q ^ j * coeff q m j) := by
    have h1 := sum_range_succ' (fun j => (-1 : R) ^ j * (q ^ j * coeff q m j)) (m + 1)
    have h2 := sum_range_succ (fun j => (-1 : R) ^ j * (q ^ j * coeff q m j)) (m + 1)
    have h3 : coeff q m (m + 1) = 0 := coeff_eq_zero_of_lt q (Nat.lt_succ_self m)
    simp only [h3, mul_zero, add_zero, pow_zero, coeff_zero_right, mul_one] at h1 h2
    rw [← h1, h2]
  unfold altSum
  rw [sum_range_succ']
  simp only [coeff_succ_succ, pow_zero, coeff_zero_right, mul_one]
  have e1 : ∑ k ∈ range (m + 1),
      (-1 : R) ^ (k + 1) * (coeff q m k + q ^ (k + 1) * coeff q m (k + 1))
      = -∑ k ∈ range (m + 1), (-1 : R) ^ k * coeff q m k
        + ∑ k ∈ range (m + 1), (-1 : R) ^ (k + 1) * (q ^ (k + 1) * coeff q m (k + 1)) := by
    rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have e2 : ∑ j ∈ range (m + 1), (-1 : R) ^ j * ((1 - q ^ j) * coeff q m j)
      = ∑ k ∈ range (m + 1), (-1 : R) ^ k * coeff q m k
        - ∑ j ∈ range (m + 1), (-1 : R) ^ j * (q ^ j * coeff q m j) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [e1, e2, ← key]
  ring

/-- Gauss's recursion `f(m+2) = (1 - q^(m+1)) f(m)` for the alternating sum of Gaussian
binomial coefficients. -/
theorem altSum_succ_succ (q : R) (m : ℕ) :
    altSum q (m + 2) = (1 - q ^ (m + 1)) * altSum q m := by
  rw [altSum_succ q (m + 1), sum_range_succ']
  simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
  unfold altSum
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [one_sub_pow_mul_coeff_succ_succ q m k]
  ring

/-- Gauss's identity: `∑_{k ≤ 2n} (-1)^k [2n choose k]_q = ∏_{j < n} (1 - q^(2j+1))`. -/
theorem altSum_two_mul (q : R) (n : ℕ) :
    altSum q (2 * n) = ∏ j ∈ range n, (1 - q ^ (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, altSum_succ_succ, ih, prod_range_succ]
    ring

/-- The alternating sum of the Gaussian binomial coefficients of odd order vanishes. -/
theorem altSum_two_mul_add_one (q : R) (n : ℕ) : altSum q (2 * n + 1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, altSum_succ_succ, ih, mul_zero]

end GaussBinomial
