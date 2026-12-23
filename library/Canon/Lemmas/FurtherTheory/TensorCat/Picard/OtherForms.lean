/-
The forms that finite semisimple module categories take elsewhere in the library.
-/
import Canon.DefectTQFT.ModuleCategory.Bicategory
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.RightForm

/-!
# Finite semisimple module categories in their other forms

Over a semisimple finite tensor category `C` the three notions of a finite semisimple module
category agree:

* `TensorCat.SemisimpleModuleCat.equivSemisimpleModuleCategory`: the left ones are those of
  `DefectTQFT.SemisimpleModuleCategory`, where the action is only asked to be bilinear;
* `TensorCat.SemisimpleModuleCat.equivRight`, of the file imported here: they are the right ones of
  `CategoryTheory.SemisimpleModuleCat` over the monoidal opposite.
-/

namespace TensorCat.SemisimpleModuleCat

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

/-- Over a semisimple category, the finite semisimple module categories are those of
`DefectTQFT.SemisimpleModuleCategory`, right exactness of the action being automatic. -/
def equivSemisimpleModuleCategory [IsSemisimple C.carrier] :
    SemisimpleModuleCat k C ≃ DefectTQFT.SemisimpleModuleCategory.{w, v, u} k C.carrier where
  toFun M :=
    { toLinearModuleCat := { carrier := M.carrier, actionLinear := M.actionLinear }
      isFiniteAbelian := M.isFiniteAbelian
      isSemisimple := M.isSemisimple }
  invFun N :=
    { carrier := N.toLinearModuleCat.carrier
      isFiniteAbelian := N.isFiniteAbelian
      isSemisimple := N.isSemisimple
      leftAction_bilinear :=
        have := N.isFiniteAbelian
        have := N.isSemisimple
        isRightExactBilinear_of_actionLinear N.toLinearModuleCat.carrier }
  left_inv _ := rfl
  right_inv _ := rfl

end TensorCat.SemisimpleModuleCat
