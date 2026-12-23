import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Cast.Defs

/-!
# A rational point of the ring `ℤ[q, q⁻¹, z]`

The ring `ℤ[q, q⁻¹, z]` of the Ocneanu trace with indeterminate parameters is the ring of
polynomials in `z` over the Laurent polynomials in `q` over the integers.  To tell two of its
elements apart it is enough to evaluate them at one rational point; this file fixes the point
`q = 2`, `z = 3`.

## Main definitions

* `HeckeAlgebraB.genericEval`: the ring homomorphism `ℤ[q, q⁻¹, z] → ℚ` with `q ↦ 2`, `z ↦ 3`.
-/

namespace HeckeAlgebraB

/-- The ring homomorphism from `ℤ[q, q⁻¹, z]` to the rational numbers with `q ↦ 2` and
`z ↦ 3`. -/
noncomputable def genericEval : Polynomial (LaurentPolynomial ℤ) →+* ℚ :=
  Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) 3

/-- The homomorphism `genericEval` sends `z` to `3`. -/
theorem genericEval_X : genericEval Polynomial.X = 3 := by
  rw [genericEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- The homomorphism `genericEval` sends `q` to `2`. -/
theorem genericEval_q : genericEval (Polynomial.C (LaurentPolynomial.T 1)) = 2 := by
  rw [genericEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  simp

/-- The homomorphism `genericEval` sends `q⁻¹` to `1 / 2`. -/
theorem genericEval_q_inv : genericEval (Polynomial.C (LaurentPolynomial.T (-1))) = 1 / 2 := by
  rw [genericEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  simp

end HeckeAlgebraB
