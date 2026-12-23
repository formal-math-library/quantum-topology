import Canon.Lemmas.GaussSum.GaussBinomial
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp

namespace GaussBinomial

open Finset

/-- The `k`-th triangular number `k (k + 1) / 2`. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

/-- `T_0 = 0`. -/
theorem tri_zero : tri 0 = 0 := rfl

/-- `T_{k+1} = T_k + (k + 1)`. -/
theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- `2 T_k = k (k + 1)`. -/
theorem two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

attribute [local simp] tri_zero coeff_zero_right

variable {K : Type*} [Field K]

/-- At a primitive `(n+1)`-th root of unity `ζ` the Gaussian binomial coefficients of order `n`
are `[n choose k]_ζ = (-1)^k ζ^(-k(k+1)/2)`, stated without inverses. -/
theorem coeff_mul_pow_tri {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ (n + 1)) :
    ∀ k : ℕ, k ≤ n → coeff ζ n k * ζ ^ tri k = (-1) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have h1 : (1 - ζ ^ (k + 1)) ≠ 0 := by
      intro h
      have : ζ ^ (k + 1) = 1 := (sub_eq_zero.mp h).symm
      exact hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero k)
        (Nat.succ_lt_succ_iff.mpr (by omega)) this
    have h2 := one_sub_pow_mul_coeff_succ ζ n k
    have h3 : ζ ^ (n - k) * ζ ^ (k + 1) = 1 := by
      rw [← pow_add, show n - k + (k + 1) = n + 1 by omega, hζ.pow_eq_one]
    apply mul_left_cancel₀ h1
    rw [tri_succ, pow_add]
    have ih' := ih hk'
    linear_combination (ζ ^ tri k * ζ ^ (k + 1)) * h2
      + (ζ ^ (k + 1) - ζ ^ (n - k) * ζ ^ (k + 1)) * ih'
      - (-1) ^ k * h3

/-- Gauss's product formula for the triangular quadratic sum at a primitive root of unity `ζ`
of odd order `2N + 1`: `∑_{k < 2N+1} ζ^(-k(k+1)/2) = ∏_{j < N} (1 - ζ^(2j+1))`. -/
theorem sum_inv_pow_tri {ζ : K} {N : ℕ} (hζ : IsPrimitiveRoot ζ (2 * N + 1)) :
    ∑ k ∈ range (2 * N + 1), (ζ ^ tri k)⁻¹ = ∏ j ∈ range N, (1 - ζ ^ (2 * j + 1)) := by
  rw [← altSum_two_mul ζ N]
  unfold altSum
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h := coeff_mul_pow_tri hζ k hk'
  have hz : ζ ^ tri k ≠ 0 := pow_ne_zero _ (hζ.ne_zero (Nat.succ_ne_zero _))
  have hsq : ((-1 : K) ^ k) * ((-1 : K) ^ k) = 1 := by
    rw [← mul_pow]; simp
  symm
  apply eq_inv_of_mul_eq_one_left
  linear_combination (-1 : K) ^ k * h + hsq

end GaussBinomial
