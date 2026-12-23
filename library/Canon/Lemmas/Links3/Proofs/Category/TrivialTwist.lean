import Canon.Lemmas.Links3.Proofs.Category.BalancedRibbon
import Canon.Published3.Category.TrivialTwist

/-!
# The trivial twist of a symmetric monoidal category

Both versions make a symmetric monoidal category balanced by the identity twist.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.TrivialTwist

/-- **The trivial twist.**  The identity balancing of a symmetric monoidal category is, under the
correspondence of balancings, the official one. -/
theorem balancedEquiv_ofSymmetric (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    BalancedRibbon.balancedEquiv C (Canon.BalancedBraided.ofSymmetric C) =
      Published3.TrivialTwist.balanced C :=
  rfl

end Published3.Links.TrivialTwist
