/-
The pairing of a Frobenius object and its self-duality.
-/
import Canon.Published.TensorCategory.FrobeniusDuality
import Canon.Published3.Frobenius.Pairing

/-!
# The pairing of a Frobenius object and its self-duality

## Main statements

* `Published3.Frobenius.pairing_eq`: the pairing of a Frobenius object is the evaluation by which
  it is its own dual;
* `Published3.Frobenius.copairing_eq`: the copairing is the coevaluation.
-/

open CategoryTheory MonoidalCategory Published.TensorCategory

namespace Published3.Frobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) [FrobeniusObj X]

/-- The pairing of a Frobenius object is the evaluation of the duality of the object with itself. -/
theorem pairing_eq : pairing X = (frobeniusExactPairing X).evaluation' := rfl

/-- The copairing of a Frobenius object is the coevaluation of its duality with itself. -/
theorem copairing_eq : copairing X = (frobeniusExactPairing X).coevaluation' := rfl

end Published3.Frobenius
