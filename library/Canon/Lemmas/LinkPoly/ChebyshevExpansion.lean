/-
The expansion of a product of copies of one polynomial, for the first Chebyshev polynomials.
-/
import Canon.Lemmas.LinkPoly.PolynomialExpansion
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Expanding the first Chebyshev polynomials

A function `f` of exponent vectors `m : ι → ℕ` is extended to a polynomial `p`, taken once for
every index, by the sum over `m` of the product of the coefficients of `X ^ (m i)` in `p` times
`f m`.  This file evaluates the sum for the polynomials `1`, `X` and, with a single index,
`X ^ 2 - 1`, and records that these are the Chebyshev polynomials `S_0`, `S_1` and `S_2` in the
forms in which the colours `1`, `2` and `3` of a coloured Jones polynomial meet them.  The
function `f` is arbitrary, so the lemmas apply to every bracket of cables.

## Main results

* `LinkPoly.sum_piFinset_prod_coeff_one_mul`, `LinkPoly.sum_piFinset_prod_coeff_X_mul`: the
  expansions of `1` and of `X`.
* `LinkPoly.sum_support_coeff_X_sq_sub_one_mul`,
  `LinkPoly.sum_piFinset_prod_coeff_X_sq_sub_one_mul`: the sum over the exponents of `X ^ 2 - 1`,
  and its expansion for a single index.
* `LinkPoly.chebyshevS_one_sub_one`, `LinkPoly.chebyshevS_two_sub_one`,
  `LinkPoly.chebyshevS_three_sub_one`, `LinkPoly.chebyshevS_natCast_one`: the values of `S`.
-/

open Polynomial

namespace LinkPoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The expansion of the constant polynomial `1`, taken once for every index, is the value of
the function at the exponents `0`. -/
theorem sum_piFinset_prod_coeff_one_mul (f : (ι → ℕ) → R) :
    ∑ m ∈ Fintype.piFinset fun _ : ι => (1 : R[X]).support,
        (∏ i, (1 : R[X]).coeff (m i)) * f m = f fun _ => 0 := by
  nontriviality R
  have h := sum_piFinset_prod_coeff_mul_monomial (R := R) (fun _ : ι => 0) f
  simp only [pow_zero] at h
  exact h

/-- The expansion of the variable `X`, taken once for every index, is the value of the function
at the exponents `1`. -/
theorem sum_piFinset_prod_coeff_X_mul (f : (ι → ℕ) → R) :
    ∑ m ∈ Fintype.piFinset fun _ : ι => (X : R[X]).support,
        (∏ i, (X : R[X]).coeff (m i)) * f m = f fun _ => 1 := by
  nontriviality R
  have h := sum_piFinset_prod_coeff_mul_monomial (R := R) (fun _ : ι => 1) f
  simp only [pow_one] at h
  exact h

/-- The sum of the coefficients of `X ^ 2 - 1` times the values of a function at the exponents is
the value at `2` minus the value at `0`. -/
theorem sum_support_coeff_X_sq_sub_one_mul (f : ℕ → R) :
    ∑ k ∈ (X ^ 2 - 1 : R[X]).support, (X ^ 2 - 1 : R[X]).coeff k * f k = f 2 - f 0 := by
  have hsub : (X ^ 2 - 1 : R[X]).support ⊆ Finset.range 3 := by
    intro k hk
    rw [Finset.mem_range]
    by_contra hk3
    have : (X ^ 2 - 1 : R[X]).coeff k = 0 := by
      rw [coeff_sub, coeff_X_pow, coeff_one, if_neg (by omega), if_neg (by omega), sub_zero]
    exact (mem_support_iff.1 hk) this
  rw [Finset.sum_subset hsub fun k _ hk => by rw [notMem_support_iff.1 hk, zero_mul]]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coeff_sub, coeff_X_pow, coeff_one]
  norm_num
  ring

/-- With a single index, the expansion of `X ^ 2 - 1` is the value of the function at the
exponent `2` minus its value at the exponent `0`. -/
theorem sum_piFinset_prod_coeff_X_sq_sub_one_mul [Unique ι] (f : (ι → ℕ) → R) :
    ∑ m ∈ Fintype.piFinset fun _ : ι => (X ^ 2 - 1 : R[X]).support,
        (∏ i, (X ^ 2 - 1 : R[X]).coeff (m i)) * f m = (f fun _ => 2) - f fun _ => 0 := by
  rw [sum_piFinset_prod_coeff_mul_of_unique (fun _ : ι => (X ^ 2 - 1 : R[X])) f]
  exact sum_support_coeff_X_sq_sub_one_mul fun k => f fun _ => k

/-- The Chebyshev polynomial of the colour `1` is `S_0 = 1`. -/
theorem chebyshevS_one_sub_one : Chebyshev.S R (((1 : ℕ) : ℤ) - 1) = 1 := by
  rw [Nat.cast_one, sub_self, Chebyshev.S_zero]

/-- The Chebyshev polynomial of the colour `2` is `S_1 = X`. -/
theorem chebyshevS_two_sub_one : Chebyshev.S R (((2 : ℕ) : ℤ) - 1) = X := by
  have h : (((2 : ℕ) : ℤ) - 1) = 1 := by norm_num
  rw [h, Chebyshev.S_one]

/-- The Chebyshev polynomial of the colour `3` is `S_2 = X ^ 2 - 1`. -/
theorem chebyshevS_three_sub_one : Chebyshev.S R (((3 : ℕ) : ℤ) - 1) = X ^ 2 - 1 := by
  have h : (((3 : ℕ) : ℤ) - 1) = 2 := by norm_num
  rw [h, Chebyshev.S_two]

/-- The Chebyshev polynomial `S_1`, with its index written as the natural number `1`, is `X`. -/
theorem chebyshevS_natCast_one : Chebyshev.S R ((1 : ℕ) : ℤ) = X := by
  rw [Nat.cast_one, Chebyshev.S_one]

end LinkPoly
