/-
The weights of colourings of foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeClass
import Canon.Lemmas.LinkPoly.FoamEvaluation.SuccessorParity

/-!
# Weights of colourings

The weight of a colouring is its sign over its denominator, so its value is the numerator times
the weight and the weight is not zero.  The positive circles of two pigments are made of their
positive sides.

* `GlFoam.Colouring.colourWeight`: the weight.
* `GlFoam.DecoratedFoam.colourValue_eq`: the value as numerator times weight.
-/

namespace GlFoam

open Triangulation

/-- The sides of the positive circles of two pigments. -/
abbrev Colouring.PositiveSides {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (c : Colouring N F) (i j : Fin N) : Type :=
  {s : Fin F.numTriangles × Fin 3 // c.IsCircleSide i j s ∧ c.IsPositiveSide i j s}

/-- The sign over the denominator: the value of a colouring of an undecorated foam. -/
noncomputable def Colouring.colourWeight {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (c : Colouring N F) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  (-1) ^ c.sign / c.denominator

/-- A value of a colouring is its numerator times its weight. -/
theorem DecoratedFoam.colourValue_eq {α : Type} [DecidableEq α] (F : DecoratedFoam α) {N : ℕ}
    (c : Colouring N F.toFoam) :
    F.colourValue c =
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) (F.numerator c) *
        c.colourWeight := by
  unfold colourValue Colouring.colourWeight
  ring

/-- The factors of a denominator do not vanish. -/
theorem algebraMap_X_sub_X_ne_zero {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
      (MvPolynomial.X i - MvPolynomial.X j) ≠ 0 := by
  rw [map_ne_zero_iff _ (IsFractionRing.injective _ _), sub_ne_zero]
  exact fun e => h (MvPolynomial.X_injective e)

/-- A denominator is not zero. -/
theorem Colouring.denominator_ne_zero {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (c : Colouring N F) : c.denominator ≠ 0 := by
  unfold denominator
  exact Finset.prod_ne_zero_iff.2 fun p hp =>
    zpow_ne_zero _ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne)

/-- A weight is not zero. -/
theorem Colouring.colourWeight_ne_zero {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (c : Colouring N F) : c.colourWeight ≠ 0 :=
  div_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) c.denominator_ne_zero

end GlFoam
