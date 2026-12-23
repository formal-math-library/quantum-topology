import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Published.LocalModule.Twist

/-!
# The twist of local modules, defined twice

A twist of a braided monoidal category that is trivial on an algebra is a twist of the local modules
over this algebra.  It is defined as `TensorCat.LocalMod.twistIso` and as
`Published.LocalModule.twist`, and the two natural isomorphisms are equal.

## Main results

* `Published.Links.LocalModuleTwist.twistIso_eq`: the two twists are equal.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published.Links.LocalModuleTwist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The twist of local modules** is the same in `TensorCat.LocalMod.twistIso` and in
`Published.LocalModule.twist`, for every algebra and every twist that is trivial on it. -/
theorem twistIso_eq {A : C} [MonObj A] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ)
    (hA : θ.hom.app A = 𝟙 A) :
    TensorCat.LocalMod.twistIso hθ hA = Published.LocalModule.twist A θ hθ hA :=
  rfl

end Published.Links.LocalModuleTwist
