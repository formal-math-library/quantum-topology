/-
The mirror curve of the figure-eight knot in the proofs.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightValue
import Canon.Lemmas.Links2.Proofs.SymmetricHomfly.Recursions
import Canon.Published2.SymmetricHomfly.FigureEight

/-!
# The mirror curve of the figure-eight knot

The proofs have their own polynomial for the value at `q = 1` of the operator that kills the
symmetrically coloured invariants of the figure-eight knot, and for its cubic factor.

## Main results

* `Published2.Links.SymmetricHomfly.isQDeformedAPolynomial_figureEight_iff`: the official
  `Q`-deformed A-polynomials of the knot are the unit multiples of the value at `q = 1`.
* `Published2.Links.SymmetricHomfly.figureEightCubicAt_comp`,
  `Published2.Links.SymmetricHomfly.figureEightCubic_eq`: the cubic is the official mirror curve, up
  to a unit and a change of variables.
-/

noncomputable section

-- the iterated Laurent and polynomial rings need more steps of pending instance search
set_option maxSynthPendingDepth 4

namespace Published2.Links.SymmetricHomfly

open Polynomial _root_.Homfly Published2.SymmetricHomfly
open scoped LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- **The polynomial of the figure-eight knot.**  The `Q`-deformed A-polynomials of its
symmetrically coloured invariants are exactly the unit multiples of the polynomial of the
proofs. -/
theorem isQDeformedAPolynomial_figureEight_iff {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly Knot.figureEight P) {A : ℤ[T;T⁻¹][X][X]} :
    IsQDeformedAPolynomial P A ↔
      ∃ r : ℤ[T;T⁻¹], IsUnit r ∧ A = C (C r) * SymColour.figureEightA := by
  rw [SymColour.eq_figureEightSeq hP]
  refine ⟨SymColour.eq_of_isQDeformedAPolynomial_figureEightSeq, ?_⟩
  rintro ⟨r, hr, rfl⟩
  exact isQDeformedAPolynomial_C_mul SymColour.isQDeformedAPolynomial_figureEightSeq hr

/-- **The cubic of the figure-eight knot in the proofs is the official mirror curve** at
`Q = a ^ 2`, up to the factor `-a ^ 2`, when `a α` is put for its outer variable.  This holds over
every commutative ring. -/
theorem figureEightCubicAt_comp (a : R) : (SymColour.figureEightCubicAt a).comp (C (C a) * X) =
    -C (C (a ^ 2)) * figureEightCurve (a ^ 2) := by
  simp only [SymColour.figureEightCubicAt, add_comp, mul_comp, C_comp, pow_comp, X_comp]
  simp only [figureEightCurve, map_mul, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat]
  ring

/-- **The cubic at a unit `a`** comes from the official mirror curve at `Q = a ^ 2`, up to the unit
`-a ^ 2`, when `a⁻¹ y` is put for its outer variable. -/
theorem figureEightCubicAt_eq (a : Rˣ) : SymColour.figureEightCubicAt (a : R) =
    -C (C ((a : R) ^ 2)) *
      (figureEightCurve ((a : R) ^ 2)).comp (C (C (↑a⁻¹ : R)) * X) := by
  have h : C (C (a : R)) * (C (C (↑a⁻¹ : R)) * X) = (X : R[X][X]) := by
    rw [← mul_assoc, ← C_mul, ← C_mul, Units.mul_inv, C_1, C_1, one_mul]
  have h1 := congrArg (comp · (C (C (↑a⁻¹ : R)) * X)) (figureEightCubicAt_comp (a : R))
  simpa only [comp_assoc, mul_comp, neg_comp, C_comp, X_comp, h, comp_X] using h1

/-- **The cubic over the Laurent polynomials** `ℤ[a, a⁻¹]` comes from the official mirror curve at
`Q = a ^ 2` in this way. -/
theorem figureEightCubic_eq {a : ℤ[T;T⁻¹]ˣ} (ha : (a : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    SymColour.figureEightCubic = -C (C ((a : ℤ[T;T⁻¹]) ^ 2)) *
      (figureEightCurve ((a : ℤ[T;T⁻¹]) ^ 2)).comp (C (C (↑a⁻¹ : ℤ[T;T⁻¹])) * X) := by
  rw [SymColour.figureEightCubic, ← ha]
  exact figureEightCubicAt_eq a

end Published2.Links.SymmetricHomfly
