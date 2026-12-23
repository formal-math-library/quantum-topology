import Canon.Lemmas.TensorCat.CStar.Conjugate.Basic
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Published.CStarTensor.ConjugateTrace

/-!
# The traces of a solution of the conjugate equations in a C*-fusion category

A C*-fusion category is a C*-tensor category with simple unit object, and its traces
`TensorCat.leftTr` and `TensorCat.rightTr` of an exact pairing are the traces
`Published.CStarTensor.leftTrace` and `Published.CStarTensor.rightTrace`.

## Main results

* `Published.Links.ConjugateTrace.isCStarTensorCategory_of_isCStarFusion`: a C*-fusion category
  is a C*-tensor category.
* `Published.Links.ConjugateTrace.leftTr_eq_leftTrace`: the left traces agree.
* `Published.Links.ConjugateTrace.rightTr_eq_rightTrace`: the right traces agree.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.ConjugateTrace

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- A C*-fusion category is a C*-tensor category. -/
theorem isCStarTensorCategory_of_isCStarFusion : IsCStarTensorCategory C :=
  have : IsCStarCat C :=
    ⟨IsUnitaryFusion.eq_zero_of_dagger_comp_self, IsCStarFusion.cstarPositive⟩
  { (IsSemisimpleCStarCategory.of_isCStarCat C).toIsCStarCategory with
    monoidalPreadditive := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    monoidalLinear := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    dagger_tensorHom := IsUnitaryFusion.dagger_tensorHom
    dagger_associator := IsUnitaryFusion.dagger_associator
    dagger_leftUnitor := IsUnitaryFusion.dagger_leftUnitor
    dagger_rightUnitor := IsUnitaryFusion.dagger_rightUnitor }

variable {C}

/-- The left trace `TensorCat.leftTr` of an exact pairing in a C*-fusion category is the left
trace `Published.CStarTensor.leftTrace` of the same pairing. -/
theorem leftTr_eq_leftTrace {X Y : C} (P : ExactPairing X Y) :
    letI := isCStarTensorCategory_of_isCStarFusion C
    leftTr P = CStarTensor.leftTrace (IsFusion.unit_end (k := ℂ) (C := C)) P :=
  rfl

/-- The right trace `TensorCat.rightTr` of an exact pairing in a C*-fusion category is the right
trace `Published.CStarTensor.rightTrace` of the same pairing. -/
theorem rightTr_eq_rightTrace {X Y : C} (P : ExactPairing X Y) :
    letI := isCStarTensorCategory_of_isCStarFusion C
    rightTr P = CStarTensor.rightTrace (IsFusion.unit_end (k := ℂ) (C := C)) P :=
  rfl

end Published.Links.ConjugateTrace
