/-
Operators on marked half planes that are onto with their added unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc

/-!
# Regular pieces

A disc is regular exactly when its linearised equation in weighted spaces, with motions of all its ends
as added unknowns, is onto.

## Main definitions

* `ScaledHalfPlane.BorderedOperator.IsOnto P`: the operator with its added unknowns is onto.
-/

open MeasureTheory

noncomputable section

namespace ScaledHalfPlane.BorderedOperator

variable {d : ℕ} {U Q : Type*} [Fintype U]

/-- Every right-hand side is taken by the operator with its added unknowns. -/
def IsOnto (P : BorderedOperator d U Q) : Prop :=
  ∀ g : Lp (Fin d → ℂ) 4 (area P.marks P.weight),
    ∃ (ξ : sections P.marks P.weight P.boundary) (y : U → ℝ), g =ᵐ[area P.marks P.weight] fun z =>
      operator P.marks P.weight P.boundary P.term ξ z + scale P.marks z • ∑ j, y j • P.vector j z

end ScaledHalfPlane.BorderedOperator

end
