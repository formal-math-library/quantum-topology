/-
Coefficients of the Chebyshev polynomials `S_n`.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coefficients of the Chebyshev polynomials `S_n`

Mathlib's `Polynomial.Chebyshev.S` is the family `S_0 = 1`, `S_1 = X`, `S_{n+2} = X S_{n+1} - S_n`.
Here are the facts about its coefficients that are needed to expand `S_n` of a cabled diagram:
`S_n` is monic of degree `n`, it has the parity of `n`, and its value at a point is the sum of its
coefficients times the powers of the point.
-/

open Polynomial

namespace LinkPoly

/-- The recursion `S_{n+2} = X S_{n+1} - S_n` of the Chebyshev polynomials with natural number
indices. -/
theorem chebyshevS_natCast_add_two (n : ℕ) :
    Chebyshev.S ℤ ((n + 2 : ℕ) : ℤ) =
      X * Chebyshev.S ℤ ((n + 1 : ℕ) : ℤ) - Chebyshev.S ℤ (n : ℤ) := by
  push_cast
  exact Chebyshev.S_add_two ℤ n

/-- The coefficient of `X ^ m` in the Chebyshev polynomial `S_n` vanishes when `m > n`. -/
theorem coeff_chebyshevS_eq_zero_of_lt (n : ℕ) :
    ∀ m : ℕ, n < m → (Chebyshev.S ℤ (n : ℤ)).coeff m = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro m hm
    have : m ≠ 0 := by omega
    simp [coeff_one, this]
  | one =>
    intro m hm
    simp only [Nat.cast_one, Chebyshev.S_one, coeff_X]
    rw [if_neg (by omega)]
  | more n ih0 ih1 =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [chebyshevS_natCast_add_two, coeff_sub, coeff_X_mul, ih1 k (by omega), ih0 (k + 1) (by omega),
      sub_zero]

/-- The coefficient of `X ^ n` in the Chebyshev polynomial `S_n` is `1`. -/
theorem coeff_chebyshevS_self (n : ℕ) : (Chebyshev.S ℤ (n : ℤ)).coeff n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih1 =>
    rw [chebyshevS_natCast_add_two, coeff_sub, coeff_X_mul, ih1,
      coeff_chebyshevS_eq_zero_of_lt n (n + 2) (by omega), sub_zero]

/-- The Chebyshev polynomial `S_n` has degree `n`. -/
theorem natDegree_chebyshevS (n : ℕ) : (Chebyshev.S ℤ (n : ℤ)).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    exact coeff_chebyshevS_eq_zero_of_lt n
  · apply le_natDegree_of_ne_zero
    rw [coeff_chebyshevS_self]
    exact one_ne_zero

/-- The Chebyshev polynomial `S_n` is monic. -/
theorem monic_chebyshevS (n : ℕ) : (Chebyshev.S ℤ (n : ℤ)).Monic := by
  rw [Monic, leadingCoeff, natDegree_chebyshevS, coeff_chebyshevS_self]

/-- The Chebyshev polynomial `S_n` has the parity of `n`: the coefficient of `X ^ m` vanishes when
`n + m` is odd. -/
theorem coeff_chebyshevS_eq_zero_of_odd (n : ℕ) :
    ∀ m : ℕ, Odd (n + m) → (Chebyshev.S ℤ (n : ℤ)).coeff m = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro m hm
    have : m ≠ 0 := by rintro rfl; simp at hm
    simp [coeff_one, this]
  | one =>
    intro m hm
    have : m ≠ 1 := by rintro rfl; exact absurd hm (by decide)
    simp only [Nat.cast_one, Chebyshev.S_one, coeff_X]
    rw [if_neg (Ne.symm this)]
  | more n ih0 ih1 =>
    intro m hm
    have h0 : Odd (n + m) := by
      rcases hm with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    rw [chebyshevS_natCast_add_two, coeff_sub, ih0 m h0, sub_zero]
    rcases m with _ | k
    · simp
    · rw [coeff_X_mul]
      refine ih1 k ?_
      rcases hm with ⟨j, hj⟩
      exact ⟨j - 1, by omega⟩

/-- The Chebyshev polynomial `S_{n-1}`, evaluated at an element `x` of a commutative ring, written
as the sum of its coefficients times the powers `x ^ m`, `m < n`.  For `n = 0` both sides are
zero. -/
theorem sum_fin_coeff_chebyshevS_mul_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∑ m : Fin n, ((Chebyshev.S ℤ ((n : ℤ) - 1)).coeff (m : ℕ) : R) * x ^ (m : ℕ) =
      aeval x (Chebyshev.S ℤ ((n : ℤ) - 1)) := by
  rcases n with _ | n
  · simp
  · have h : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [h, aeval_eq_sum_range, natDegree_chebyshevS, Fin.sum_univ_eq_sum_range
      (fun m => ((Chebyshev.S ℤ (n : ℤ)).coeff m : R) * x ^ m) (n + 1)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [zsmul_eq_mul]

end LinkPoly
