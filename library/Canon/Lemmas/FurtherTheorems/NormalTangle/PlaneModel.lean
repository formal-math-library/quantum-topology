/-
The category of framed tangles in the plane.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Plane
import Canon.Lemmas.PlaneTangle.Classes
import Canon.FurtherTheorems.NormalTangle.Representatives

/-!
# The category of framed tangles in the plane

Isotopy classes of framed tangles in the plane are the morphisms of the category of words of cups
and caps.

## Main definitions

* `FurtherTheorems.planeModel`
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat PlaneTangle

noncomputable section

namespace FurtherTheorems

/-- **The category of framed tangles in the plane.** -/
def planeModel : TangleModel plane :=
  Supplements.TangleModel.ofHoms (Equiv.refl (List Bool)) (fun M => toHom M)
    (homOf_eq_iff := fun _ _ => toHom_eq_iff)
    (exists_isStack := exists_isStack_toHom)
    (signs_tensorUnit := rfl)
    (signs_tensorObj := fun _ _ => rfl)
    (signs_dual := Autonomous.WordCat.leftDual_as)
    (exists_isBeside := exists_isBeside_toHom)
    (exists_isMirror := exists_isMirror_toHom)
    (exists_associator := fun X Y Z => exists_isUpright_toHom (List.append_assoc X.as Y.as Z.as))
    (exists_leftUnitor := fun X => exists_isUpright_toHom (List.nil_append X.as))
    (exists_rightUnitor := fun X => exists_isUpright_toHom (List.append_nil X.as))
    (exists_isCup := fun _ => exists_isCup_toHom)
    (exists_isCrossing := fun hk => absurd hk (Nat.lt_irrefl 0))

end FurtherTheorems
