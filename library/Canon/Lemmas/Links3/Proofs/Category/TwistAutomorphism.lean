/-
The twist of a balanced braided category as an automorphism of the identity functor.
-/
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMoveTurn
import Canon.TensorCat.Ribbon

/-!
# The twist as an automorphism of the identity functor

The proofs give the twist of a balanced braided category object by object and collect it in the
automorphism `Canon.twistAut` of the identity functor.  These automorphisms are the official twists
`TensorCat.IsTwist`, and each official twist comes from exactly one balanced structure.

## Main definition and result

* `Published3.Links.TwistAutomorphism.isTwist_twistAut`: the automorphism is an official twist.
* `Published3.Links.TwistAutomorphism.equiv`: balanced structures and official twists.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.TwistAutomorphism

universe v u

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The automorphism of the identity functor that the twist of the proofs gives is a twist. -/
theorem isTwist_twistAut [Canon.BalancedBraided A] : TensorCat.IsTwist (Canon.twistAut A) :=
  Canon.BalancedBraided.twist_tensor

/-- The balanced structures of the proofs on a braided category and its official twists are the same
data, by the automorphism of the identity functor. -/
def equiv : Canon.BalancedBraided A ≃ {θ : 𝟭 A ≅ 𝟭 A // TensorCat.IsTwist θ} where
  toFun _ := ⟨Canon.twistAut A, isTwist_twistAut A⟩
  invFun θ :=
    { twist X := θ.1.app X
      twist_naturality f := θ.1.hom.naturality f
      twist_tensor := θ.2 }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.TwistAutomorphism
