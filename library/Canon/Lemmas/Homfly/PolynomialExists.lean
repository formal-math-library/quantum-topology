import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.LinkPoly.HomflyExistence
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.LinearCombination

/-!
# Existence of the HOMFLY polynomial for an invertible `z`; a rational point of `ℤ[l, l⁻¹, m, m⁻¹]`

A HOMFLY polynomial of oriented links with parameters a unit `a` and an element `z`
(`Homfly.IsHomflyPolynomial a z`) exists as soon as `z` is invertible, since `z` then divides
`a - a⁻¹`.  The file also fixes a rational point of the ring of Laurent polynomials in two
variables, at which elements of this ring can be told apart.

## Main results

* `Homfly.exists_isHomflyPolynomial_of_isUnit`: existence for a unit `a` and an invertible `z`.
* `Homfly.IsHomflyPolynomial.mul_unlink_two`: `z P(O₂) = a - a⁻¹` for the trivial link `O₂` with
  two components.
* `Homfly.laurentEval`: the ring homomorphism from Laurent polynomials in an outer variable over
  Laurent polynomials in an inner variable over `ℤ` to `ℚ` that sends the inner variable to `2`
  and the outer variable to `3`.
-/

open scoped Manifold

namespace Homfly

/-- **Existence of the HOMFLY polynomial for an invertible `z`.**  For a unit `a` and an invertible
element `z` of a commutative ring there is a function on the oriented links of the 3-sphere with
at least one component that is a HOMFLY polynomial with the parameters `a` and `z`. -/
theorem exists_isHomflyPolynomial_of_isUnit {R : Type*} [CommRing R] (a : Rˣ) {z : R}
    (hz : IsUnit z) :
    ∃ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R,
      IsHomflyPolynomial a z P := by
  obtain ⟨w, hw⟩ := hz.exists_right_inv
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z (w * ((a : R) - ((a⁻¹ : Rˣ) : R)))
    (by linear_combination ((a : R) - ((a⁻¹ : Rˣ) : R)) * hw)
  obtain ⟨P, hP, -⟩ := exists_isHomflyPolynomial_of_isHomflyPT hz.isRegular.left hF
  exact ⟨P, hP⟩

/-- A HOMFLY polynomial `P` with the parameters `a` and `z` satisfies `z P(O₂) = a - a⁻¹` on the
trivial link `O₂` with two components: the skein relation of a curl in the unknot. -/
theorem IsHomflyPolynomial.mul_unlink_two {R : Type*} [CommRing R] {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (h : IsHomflyPolynomial a z P) :
    z * P 1 (Knot.unlink 2).toSphere = (a : R) - ((a⁻¹ : Rˣ) : R) := by
  rw [h.unlink_succ 0, Knot.unlink_one_eq_unknot, h.2.1, mul_one]

/-- The ring homomorphism from the Laurent polynomials in an outer variable, with coefficients
the Laurent polynomials in an inner variable over the integers, to the rational numbers that
sends the inner variable to `2` and the outer variable to `3`. -/
noncomputable def laurentEval : LaurentPolynomial (LaurentPolynomial ℤ) →+* ℚ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero))
    (Units.mk0 3 three_ne_zero)

/-- The homomorphism `laurentEval` sends the power `n` of the outer variable to `3 ^ n`. -/
theorem laurentEval_T (n : ℤ) : laurentEval (LaurentPolynomial.T n) = 3 ^ n := by
  rw [laurentEval, LaurentPolynomial.eval₂_T]
  simp

/-- The homomorphism `laurentEval` sends the power `n` of the inner variable to `2 ^ n`. -/
theorem laurentEval_C_T (n : ℤ) :
    laurentEval (LaurentPolynomial.C (LaurentPolynomial.T n)) = 2 ^ n := by
  rw [laurentEval, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  simp

end Homfly
