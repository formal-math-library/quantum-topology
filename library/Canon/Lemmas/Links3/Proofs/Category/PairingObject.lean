/-
The pairing object of the Drinfeld centre of a braided category.
-/
import Canon.Other.Proofs.Lemmas.Category.Center.Factorizable
import Canon.Published3.Category.PairFunctor

/-!
# The pairing object of the Drinfeld centre

For a braided category `C` with finitely many classes of simple objects, the proofs on factorizable
categories use the direct sum, over the simple objects `s`, of the products in the Drinfeld centre
of the dual of `s`, crossed by the braiding, with `s`, crossed by the inverse braiding.  These
products are the values at the pairs `(sᘁ, s)` of the canonical functor of two variables from `C` to
its Drinfeld centre, the official notion `Published3.DrinfeldCenter.pairFunctor`.

## Main statement

* `exists_isBilimit_pairingObj`: the object as a direct sum of values of the canonical functor.
-/

universe v u

namespace Published3.Links.PairingObject

open CategoryTheory CategoryTheory.Limits

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **The pairing object.**  The object of the Drinfeld centre that the proofs pair with is the
direct sum of the values of the canonical functor at the pairs `(sᘁ, s)`, for one simple object `s`
of each isomorphism class. -/
theorem exists_isBilimit_pairingObj (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] [BraidedCategory C] [Finite (Canon.SimpleClass C)] :
    ∃ b : Bicone fun s : Canon.SimpleClass C =>
        (Published3.DrinfeldCenter.pairFunctor C).obj ((s.repᘁ : C), s.rep),
      b.pt = Canon.DrinfeldCenter.pairingObj C ∧ Nonempty b.IsBilimit :=
  ⟨biproduct.bicone (Canon.DrinfeldCenter.pairingSummand C), rfl,
    ⟨biproduct.isBilimit (Canon.DrinfeldCenter.pairingSummand C)⟩⟩

end Published3.Links.PairingObject
