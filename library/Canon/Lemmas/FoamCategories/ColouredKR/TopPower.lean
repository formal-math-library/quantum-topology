import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Multiples of a power of the top coefficient

If the product of two polynomials, the second of constant coefficient `1`, stops at the degree
of the first, then a high power of the top coefficient of the first kills the other coefficients
of the second and so turns the coefficients of the first into those of the product.

## Main results

* `FoamCat.topPow_mul_coeff_eq`: the coefficients of the first factor.
-/

open Polynomial

namespace FoamCat

variable {A : Type*} [CommRing A] {P Q : A[X]} {n c : ℕ}

/-- The power of the top coefficient kills the positive coefficients of the second factor. -/
theorem topPow_mul_coeff_eq_zero (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ c)
    (hPQ : ∀ i, n < i → (P * Q).coeff i = 0) {j : ℕ} (hj : 1 ≤ j) :
    P.coeff n ^ c * Q.coeff j = 0 := by
  suffices key : ∀ m j, 1 ≤ j → j ≤ c → c ≤ j + m → P.coeff n ^ (c + 1 - j) * Q.coeff j = 0 by
    by_cases hjc : j ≤ c
    · rw [show c = j - 1 + (c + 1 - j) by omega, pow_add, mul_assoc, key c j hj hjc (by omega),
        mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), mul_zero]
  intro m
  induction m with
  | zero =>
    intro j hj hjc hc
    obtain rfl : j = c := by omega
    have h := hPQ (n + j) (by omega)
    rw [coeff_mul_add_eq_of_natDegree_le hP hQ] at h
    simpa [show j + 1 - j = 1 by omega] using h
  | succ m ih =>
    intro j hj hjc hc
    have h := congrArg (P.coeff n ^ (c - j) * ·) (hPQ (n + j) (by omega))
    simp only [mul_zero] at h
    rw [coeff_mul, Finset.mul_sum, Finset.sum_eq_single (n, j) ?_
      (fun hn => absurd (Finset.mem_antidiagonal.2 rfl) hn)] at h
    · rw [show c + 1 - j = c - j + 1 by omega, pow_succ, mul_assoc]
      exact h
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : n < x.1
      · rw [show P.coeff x.1 = 0 from coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, mul_zero]
      by_cases hx2 : c < x.2
      · rw [show Q.coeff x.2 = 0 from coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
      have hlt : j < x.2 := by
        rcases lt_trichotomy x.2 j with h' | h' | h'
        · omega
        · exact absurd (Prod.ext (show x.1 = n by omega) h') hne
        · exact h'
      rw [show c - j = x.2 - 1 - j + (c + 1 - x.2) by omega, pow_add,
        show P.coeff n ^ (x.2 - 1 - j) * P.coeff n ^ (c + 1 - x.2) *
            (P.coeff x.1 * Q.coeff x.2) =
          P.coeff n ^ (x.2 - 1 - j) * P.coeff x.1 *
            (P.coeff n ^ (c + 1 - x.2) * Q.coeff x.2) by ring,
        ih x.2 (by omega) (by omega) (by omega), mul_zero]

/-- **The power of the top coefficient turns the first factor into the product.** -/
theorem topPow_mul_coeff_eq (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ c) (hQ0 : Q.coeff 0 = 1)
    (hPQ : ∀ i, n < i → (P * Q).coeff i = 0) (i : ℕ) :
    P.coeff n ^ c * P.coeff i = P.coeff n ^ c * (P * Q).coeff i := by
  rw [coeff_mul, Finset.mul_sum, Finset.sum_eq_single (i, 0) ?_
    (fun hn => absurd (Finset.mem_antidiagonal.2 (add_zero i)) hn), hQ0, mul_one]
  intro x hx hne
  rw [Finset.mem_antidiagonal] at hx
  have hx2 : 1 ≤ x.2 := by
    by_contra h
    exact hne (Prod.ext (show x.1 = i by omega) (show x.2 = 0 by omega))
  rw [mul_left_comm, topPow_mul_coeff_eq_zero hP hQ hPQ hx2, mul_zero]

end FoamCat
