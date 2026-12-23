import Canon.Other.Proofs.Category.ObjectGrading
import Canon.RelativeModular.Grading

/-!
# Two definitions of a grading of the objects of a monoidal category

`Canon.IsObjectGrading` and `RelativeModular.IsGrading` are both about a family of classes of
objects indexed by a commutative group.

## Main result

* `isObjectGrading_iff`: the two conditions are equivalent.
-/

open CategoryTheory

namespace Published3.Links.ObjectGrading

/-- **Gradings of objects agree**: a family of classes of objects is a grading in the sense of
`Canon.IsObjectGrading` exactly when it is one in the sense of `RelativeModular.IsGrading`. -/
theorem isObjectGrading_iff {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [RightRigidCategory C] {G : Type*} [AddCommGroup G] (deg : G → ObjectProperty C) :
    Canon.IsObjectGrading deg ↔ RelativeModular.IsGrading deg :=
  ⟨fun h => ⟨h.tensor, h.rightDual, fun hV hW hne => h.hom_eq_zero hne hV hW⟩,
    fun h => ⟨h.tensor_mem, h.rightDual_mem, fun hne hV hW => h.eq_zero_of_ne hV hW hne⟩⟩

end Published3.Links.ObjectGrading
