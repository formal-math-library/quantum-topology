/-
The chosen cells form the dicategory of nets.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.CellClauses
import Canon.Lemmas.Supplements.ConformalNets.HasIdentityCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.DicategoryObject
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.NetMorphisms
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory

/-!
# The chosen cells form the dicategory of nets

The operations on the cells of nets are those of nets, and the chosen coherence cells are the maps
of the source.

## Main results

* `FurtherTheory.ConformalNets.hasNetOperations`: the operations are those of nets.
* `FurtherTheory.ConformalNets.isNetsDicategory`: they are the cells of nets.
-/

open CategoryTheory ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

/-- **The chosen operations are those of nets, defects and sectors.** -/
theorem hasNetOperations (C : LawfulChoices) :
    HasNetOperations C.op C.transformations.toOperations where
  cells := ⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  id₁ := HEq.rfl
  hcomp := ⟨_, HEq.rfl, C.op.isDefectFusionFunctor_compFunctor⟩
  id₂ := ⟨_, HEq.rfl, C.op.isVacuumFunctor⟩
  vcomp := ⟨_, HEq.rfl, C.op.isVerticalFusionFunctor_vertFunctor⟩
  whiskerR := ⟨_, HEq.rfl, C.op.isRightWhiskerFunctor_whiskerRightFunctor⟩
  whiskerL := ⟨_, HEq.rfl, C.op.isLeftWhiskerFunctor_whiskerLeftFunctor⟩
  identities := ⟨_, fun _ _ D => C.leftVacuumTwist D, fun _ _ D => C.rightVacuumTwist D, _, _,
    C.op.isLeftUnitFunctor C.gap.isLeftCollapse C.isLeftTwist,
    (congrArg (IsRightUnitFunctor C.op · _ _) C.gap.reflection_left).mpr
      (C.op.isRightUnitFunctor C.gap.isRightCollapse C.isRightTwist), HEq.rfl, HEq.rfl⟩

/-- **The chosen cells are those of nets, defects and sectors.** -/
theorem isNetsDicategory (C : LawfulChoices) : IsNetsDicategory C.op C.transformations where
  interchange := { hasNetOperations C with vacuumFusion := exists_interchange C }
  topId := exists_topId C
  bottomId := exists_bottomId C
  vassoc := exists_vassoc C
  hassoc := exists_hassoc C
  whiskerAssocM := exists_whiskerAssocM C
  identityCells := Supplements.ConformalNets.hasIdentityCells C
  tensor := ⟨spatialTensor, hasNetTensorCells⟩

end FurtherTheory.ConformalNets

end
