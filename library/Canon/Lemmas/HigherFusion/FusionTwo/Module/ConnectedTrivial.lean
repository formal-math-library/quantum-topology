import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.Bicategory.ConnectedIntegerModel

/-!
# The trivial action on the connected integers

Every monoidal bicategory acts on the connected integers by the projection. All objects of this
module are joined by 1-morphisms, but the action moves none of them.

* `HigherFusion.ConnectedTrivial.trivialAction MC`: the trivial action.
-/

universe w₁ v₁ u₁

namespace HigherFusion.ConnectedTrivial

open CategoryTheory Bicategory ConnectedIntegerModel
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (MC : MonoidalBicategory C)

/-- The trivial action on the connected integers: the projection. -/
def trivialAction : ModuleTwoCategory MC KObj where
  act := (CategoryTheory.Bicategory.Prod.snd C KObj).toPseudofunctor
  assoc := kEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  unit := kEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  pentagonator _ _ _ _ := isoOfInt rfl 0
  pentagonator_naturality _ _ _ _ := rfl
  lambda _ _ := isoOfInt rfl 0
  lambda_naturality _ _ := rfl
  mu _ _ := isoOfInt rfl 0
  mu_naturality _ _ := rfl
  associahedron _ _ _ _ _ := rfl
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

end HigherFusion.ConnectedTrivial
