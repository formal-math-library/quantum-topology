/-
Chebyshev polynomials `S_n` at the value of a loop of the Kauffman bracket.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The Chebyshev polynomials `S_n` at `-A² - A⁻²`

The Kauffman bracket gives a circle the value `-A² - A⁻²`.  Evaluating the Chebyshev polynomial
`S_n` (Mathlib's `Polynomial.Chebyshev.S`: `S_0 = 1`, `S_1 = X`, `S_{n+2} = X S_{n+1} - S_n`) there
gives `(-1)^n` times the quantum integer `[n+1] = A^{2n} + A^{2n-4} + ⋯ + A^{-2n}`.  These lemmas
are about Laurent polynomials alone; the variable `A` is `LaurentPolynomial.T 1`.
-/

open Polynomial LaurentPolynomial

namespace LinkPoly

/-- Product of two powers of the variable of a Laurent polynomial ring, with the exponent of the
result given up to a proof of equality. -/
theorem T_mul_T_of_eq {a b c : ℤ} (h : a + b = c) :
    (T a : LaurentPolynomial ℤ) * T b = T c := by
  rw [← T_add, h]

/-- `(A² - A⁻²) · S_n(-A² - A⁻²) = (-1)^n (A^{2n+2} - A^{-2n-2})`: the Chebyshev polynomial `S_n` at
the value of a loop is `(-1)^n` times the quantum integer `[n+1]`, written without division. -/
theorem T_sub_mul_aeval_chebyshevS (n : ℕ) :
    (T 2 - T (-2) : LaurentPolynomial ℤ) * aeval (-T 2 - T (-2) : LaurentPolynomial ℤ)
        (Chebyshev.S ℤ (n : ℤ)) =
      (-1) ^ n * (T (2 * (n : ℤ) + 2) - T (-(2 * (n : ℤ) + 2))) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Chebyshev.S_one, aeval_X, pow_one]
    have h1 : (T 2 : LaurentPolynomial ℤ) * T 2 = T 4 := T_mul_T_of_eq (by norm_num)
    have h2 : (T (-2) : LaurentPolynomial ℤ) * T (-2) = T (-4) := T_mul_T_of_eq (by norm_num)
    have h3 : (T 2 : LaurentPolynomial ℤ) * T (-2) = 1 := by rw [← T_add]; norm_num
    have h4 : (T (-2) : LaurentPolynomial ℤ) * T 2 = 1 := by rw [← T_add]; norm_num
    norm_num
    linear_combination (-1 : LaurentPolynomial ℤ) * h1 + h2 - h3 + h4
  | more n ih0 ih1 =>
    have hS : Chebyshev.S ℤ ((n + 2 : ℕ) : ℤ) =
        X * Chebyshev.S ℤ ((n + 1 : ℕ) : ℤ) - Chebyshev.S ℤ (n : ℤ) := by
      push_cast
      exact Chebyshev.S_add_two ℤ n
    rw [hS, map_sub, map_mul, aeval_X, mul_sub, mul_left_comm, ih0, ih1]
    have e1 : (T 2 : LaurentPolynomial ℤ) * T (2 * ((n + 1 : ℕ) : ℤ) + 2) =
        T (2 * ((n + 2 : ℕ) : ℤ) + 2) := T_mul_T_of_eq (by push_cast; ring)
    have e2 : (T (-2) : LaurentPolynomial ℤ) * T (2 * ((n + 1 : ℕ) : ℤ) + 2) =
        T (2 * (n : ℤ) + 2) := T_mul_T_of_eq (by push_cast; ring)
    have e3 : (T 2 : LaurentPolynomial ℤ) * T (-(2 * ((n + 1 : ℕ) : ℤ) + 2)) =
        T (-(2 * (n : ℤ) + 2)) := T_mul_T_of_eq (by push_cast; ring)
    have e4 : (T (-2) : LaurentPolynomial ℤ) * T (-(2 * ((n + 1 : ℕ) : ℤ) + 2)) =
        T (-(2 * ((n + 2 : ℕ) : ℤ) + 2)) := T_mul_T_of_eq (by push_cast; ring)
    rw [pow_succ (-1 : LaurentPolynomial ℤ) (n + 1), pow_succ (-1 : LaurentPolynomial ℤ) n]
    linear_combination ((-1 : LaurentPolynomial ℤ) ^ n) * (e1 + e2 - e3 - e4)

/-- `(A² - A⁻²) · (A^{2n} + A^{2n-4} + ⋯ + A^{-2n}) = A^{2n+2} - A^{-2n-2}`: the telescoping sum
behind the quantum integer `[n+1]`. -/
theorem T_sub_mul_sum_T (n : ℕ) :
    (T 2 - T (-2) : LaurentPolynomial ℤ) *
        ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ)) =
      T (2 * (n : ℤ) + 2) - T (-(2 * (n : ℤ) + 2)) := by
  have key : ∀ m : ℕ, (T 2 - T (-2) : LaurentPolynomial ℤ) *
      ∑ j ∈ Finset.range m, T (2 * (n : ℤ) - 4 * (j : ℤ)) =
        T (2 * (n : ℤ) + 2) - T (2 * (n : ℤ) + 2 - 4 * (m : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul]
      have e1 : (T 2 : LaurentPolynomial ℤ) * T (2 * (n : ℤ) - 4 * (m : ℤ)) =
          T (2 * (n : ℤ) + 2 - 4 * (m : ℤ)) := T_mul_T_of_eq (by ring)
      have e2 : (T (-2) : LaurentPolynomial ℤ) * T (2 * (n : ℤ) - 4 * (m : ℤ)) =
          T (2 * (n : ℤ) + 2 - 4 * ((m + 1 : ℕ) : ℤ)) := T_mul_T_of_eq (by push_cast; ring)
      rw [e1, e2]
      ring
  rw [key (n + 1)]
  congr 2
  push_cast
  ring

/-- `A² - A⁻²` is not zero. -/
theorem T_two_sub_T_neg_two_ne_zero : (T 2 - T (-2) : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have h2 : (T 2 : LaurentPolynomial ℤ) = T (-2) := sub_eq_zero.1 h
  have h3 := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 2) h2
  simp at h3

/-- `S_n(-A² - A⁻²) = (-1)^n (A^{2n} + A^{2n-4} + ⋯ + A^{-2n})`: the Chebyshev polynomial `S_n` at
the value of a loop is `(-1)^n` times the quantum integer `[n+1]`. -/
theorem aeval_chebyshevS_loop (n : ℕ) :
    aeval (-T 2 - T (-2) : LaurentPolynomial ℤ) (Chebyshev.S ℤ (n : ℤ)) =
      (-1) ^ n * ∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ)) := by
  apply mul_left_cancel₀ T_two_sub_T_neg_two_ne_zero
  rw [T_sub_mul_aeval_chebyshevS, mul_left_comm, T_sub_mul_sum_T]

end LinkPoly
