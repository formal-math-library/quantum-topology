import Canon.HigherFusion.FusionTwo.SyllepticCentre

/-!
# Transparent endomorphisms of the unit

* `FurtherProofs.EmergentFermions.IsTransparentAt`: the double braiding of an endomorphism of the
  unit of a braided monoidal 2-category with an object is trivial.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}

/-- An endomorphism of the unit of a braided monoidal 2-category is **transparent at** an object
`b` when the double braiding of the unit with `b` has a trivialisation which commutes with it. -/
def IsTransparentAt (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator
    MZ.associahedron MZ.tensorUnit MZ.twoUnitors)
    (f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) (b : Z) : Prop :=
  ∃ η : (doubleBraiding Br.braiding).app (MZ.tensorUnit.unit, b) ≅ 𝟙 _,
    HigherFusion.CommutesWith (doubleBraiding Br.braiding) η η (f ×ₘ 𝟙 b)

end FurtherProofs.EmergentFermions
