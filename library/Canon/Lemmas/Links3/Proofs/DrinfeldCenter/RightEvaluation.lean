import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Lemmas.Links3.Proofs.DrinfeldCenter.LeftDual
import Canon.Other.Proofs.Category.Center.Pivotal
import Canon.Published3.TensorCat.PivotalDuality
import Canon.TensorCat.DrinfeldCenter.InducedPivotal

/-!
# The right evaluation of the Drinfeld centre

`Canon.DrinfeldCenter C` and `TensorCat.DrinfeldCenter C` are both Mathlib's `Center C`, with the
same tensor product and the same right duals.  For a pivotal category `C` the pairing of an object
of the centre with its right dual is, in either, the right evaluation of `C`.

## Main results

* `dualObj_eq`: the two right duals of an object of the centre are equal.
* `dualPivotalEv_eq`: the two pairings of an object with its right dual are equal.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.CenterRightEvaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dual `Canon.DrinfeldCenter.dualObj X` of an object `X` of the Drinfeld centre is the
right dual `Xᘁ` for the rigid structure `TensorCat.DrinfeldCenter.instRigidCategory`: it has the
same underlying object and the same half-braiding. -/
theorem dualObj_eq (X : TensorCat.DrinfeldCenter C) :
    (Canon.DrinfeldCenter.dualObj (C := C) X : TensorCat.DrinfeldCenter C) = Xᘁ := by
  exact congrArg (Sigma.mk ((Sigma.fst X : C)ᘁ : C))
    (CenterLeftDual.halfBraiding_ext fun U => congrArg Iso.inv (Iso.ext rfl))

/-- For a pivotal category `C`, the pairing `Canon.DrinfeldCenter.dualPivotalEv X` of an object `X`
of the Drinfeld centre with its right dual is `Published3.rightEvaluation X` for the pivotal
structure `TensorCat.DrinfeldCenter.inducedPivotal C`, once the two right duals are identified. -/
theorem dualPivotalEv_eq [PivotalCategoryB C] (X : TensorCat.DrinfeldCenter C) :
    letI := PivotalCategoryB.toOther C
    eqToHom (congrArg (X ⊗ ·) (dualObj_eq X)) ≫ rightEvaluation X =
      (Canon.DrinfeldCenter.dualPivotalEv (C := C) X :
        X ⊗ (Canon.DrinfeldCenter.dualObj (C := C) X : TensorCat.DrinfeldCenter C) ⟶
          𝟙_ (TensorCat.DrinfeldCenter C)) := by
  refine TensorCat.DrinfeldCenter.hom_ext
    (((TensorCat.DrinfeldCenter.forget C).map_comp _ _).trans ?_)
  exact (congrArg (· ≫ _) (eqToHom_map (TensorCat.DrinfeldCenter.forget C) _)).trans
    (Category.id_comp _)

end Published3.Links.CenterRightEvaluation
