import Canon.Lemmas.FurtherTheory.SheafColimits.MonoidalProduct
import Canon.Lemmas.FurtherNotions.SelfModule.Sheaves

/-!
# The tensor product of sheaves preserves colimits in each variable

## Main results

* `FurtherNotions.preservesColimitsInEachVariable_sheafTensor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **The tensor product of sheaves** on any prestack preserves small colimits in each variable. -/
theorem preservesColimitsInEachVariable_sheafTensor
    {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ QCoh Y}
    (hT : (sheafTensor Y).IsTensorProduct T) : PreservesColimitsInEachVariable.{u} T := by
  have := (sheafTensor Y).isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying (sheafTensor Y).proj : SSet.{u + 1}) := quasicategory_fibre _ _
  exact FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor
    (sheafTensor Y) (_root_.FurtherTheory.SheafColimits.isCocomplete_qcoh Y)
    (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK =>
      ((isCompatibleWithColimitsOfShape_id_iff K _).1
        (_root_.FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_qcohProj hK Y)).2 2 i V
          G hG) hT

end FurtherNotions
