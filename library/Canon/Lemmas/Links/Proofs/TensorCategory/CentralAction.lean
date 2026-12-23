import Canon.Lemmas.TensorCat.GroupTheoretical.TrivializedAction
import Canon.Published.TensorCategory.CentralAction

/-!
# The half-braiding of a central object with a module functor

An object `X` of the Drinfeld centre of a monoidal category `C` acts on a module category `M` by a
module functor, and this functor commutes with every module functor `F : M ⥤ M`. The isomorphism
that exchanges the two is `TensorCat.GroupTheoretical.Trivialized.swapHom`. It is the half-braiding
of the object `Published.TensorCategory.centralAction k M X` of the Drinfeld centre of the dual
category.

## Main results

* `Published.Links.CentralAction.centerObj_eq`: the module functor of a central object.
* `Published.Links.CentralAction.swapHom_eq`: the half-braiding.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat

namespace Published.Links.CentralAction

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type*} [Category* M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ c : C, PreservesFiniteColimits (actionLeft M c)]

variable (k M) in
/-- The module functor `TensorCat.centerObj` by which a central object acts is the module functor of
`Published.TensorCategory.centralAction`. -/
theorem centerObj_eq (X : DrinfeldCenter C) :
    centerObj k M X = (DrinfeldCenter.forget _).obj (TensorCategory.centralAction k M X) :=
  rfl

/-- **`TensorCat.GroupTheoretical.Trivialized.swapHom` agrees with
`Published.TensorCategory.centralAction`.** The action of a central object `X` has a half-braiding
with every module functor `F`. This half-braiding is the morphism `swapHom X F` of module functors
from `X ⊙ₗ F -` to `F (X ⊙ₗ -)`. -/
theorem swapHom_eq (X : DrinfeldCenter C) (F : ModuleEnd k C M) :
    GroupTheoretical.Trivialized.swapHom X F =
      (DrinfeldCenter.halfBraiding (TensorCategory.centralAction k M X) F).hom :=
  rfl

end Published.Links.CentralAction
