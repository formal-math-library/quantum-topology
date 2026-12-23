import Canon.Homfly.Polynomial
import Canon.Lemmas.Homfly.PolynomialExists
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# First values of the HOMFLY polynomial `Homfly.polynomial`, and sums over its terms

The function `Homfly.polynomial` is a HOMFLY polynomial with the parameters `l⁻¹` and `m`.  This
file records that fact with the values on the unknot and on the trivial link with two components,
and the rules by which a sum over the terms of a Laurent polynomial with integer coefficients is
computed: it is additive, and its value on a monomial is the summand of that monomial.

## Main results

* `Homfly.polynomial_isHomflyPolynomial`: the defining property of `Homfly.polynomial`.
* `Homfly.polynomial_unknot`, `Homfly.polynomial_unlink_two`: two values.
* `Homfly.coeff_C_mul_T`: the coefficients of a monomial in the outer variable.
* `Homfly.sum_coeff_add`, `Homfly.sum_coeff_sub`, `Homfly.sum_coeff_C_mul_T`: sums over the terms
  of a Laurent polynomial.
-/

open scoped Manifold

namespace Homfly

open Knot LaurentPolynomial

/-- The function `polynomial` is a HOMFLY polynomial with the parameters `l⁻¹` and `m`. -/
theorem polynomial_isHomflyPolynomial :
    IsHomflyPolynomial laurentV⁻¹ (T 1)
      (fun (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) =>
        polynomial L) :=
  Classical.choose_spec exists_isHomflyPolynomial_laurent

/-- The HOMFLY polynomial of the unknot is `1`. -/
theorem polynomial_unknot : polynomial unknot.toSphere = 1 :=
  polynomial_isHomflyPolynomial.2.1

/-- The trivial link with two components has the HOMFLY polynomial `(l⁻¹ - l) m⁻¹`. -/
theorem polynomial_unlink_two :
    polynomial (unlink 2).toSphere = C (T (-1) - T 1) * T (-1) := by
  have h := polynomial_isHomflyPolynomial.mul_unlink_two
  rw [inv_inv] at h
  have h2 : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * polynomial (unlink 2).toSphere =
      C (T (-1)) - C (T 1) := h
  have hz : (T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) * T 1 = 1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  calc polynomial (unlink 2).toSphere
      = T (-1) * T 1 * polynomial (unlink 2).toSphere := by rw [hz, one_mul]
    _ = T (-1) * (C (T (-1)) - C (T 1)) := by rw [mul_assoc, h2]
    _ = C (T (-1) - T 1) * T (-1) := by rw [map_sub, mul_comm]

/-- The coefficients of a monomial `q m ^ j` in the outer variable. -/
theorem coeff_C_mul_T {R : Type*} [Semiring R] (q : R) (j l : ℤ) :
    (C q * T j : LaurentPolynomial R).coeff l = if j = l then q else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- A sum over the terms of a Laurent polynomial with integer coefficients, with a summand that
is the coefficient times a rational number depending on the exponent, is additive. -/
theorem sum_coeff_add (p q : LaurentPolynomial ℤ) (w : ℤ → ℚ) :
    ((p + q).coeff.sum fun j c => (c : ℚ) * w j) =
      (p.coeff.sum fun j c => (c : ℚ) * w j) + q.coeff.sum fun j c => (c : ℚ) * w j := by
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun j => by simp) (fun j c₁ c₂ => by push_cast; ring)

/-- Such a sum takes differences to differences. -/
theorem sum_coeff_sub (p q : LaurentPolynomial ℤ) (w : ℤ → ℚ) :
    ((p - q).coeff.sum fun j c => (c : ℚ) * w j) =
      (p.coeff.sum fun j c => (c : ℚ) * w j) - q.coeff.sum fun j c => (c : ℚ) * w j := by
  rw [eq_sub_iff_add_eq, ← sum_coeff_add, sub_add_cancel]

/-- Such a sum over the one term of a monomial `c l ^ j` is the summand of that term. -/
theorem sum_coeff_C_mul_T (c j : ℤ) (w : ℤ → ℚ) :
    ((C c * T j : LaurentPolynomial ℤ).coeff.sum fun j c => (c : ℚ) * w j) = (c : ℚ) * w j := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

end Homfly
