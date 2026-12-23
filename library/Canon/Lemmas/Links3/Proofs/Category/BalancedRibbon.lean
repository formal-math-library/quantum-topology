import Canon.Lemmas.Links3.Proofs.Category.CanonicalPivotal
import Canon.Other.Proofs.Lemmas.Category.Braided.Balanced

/-!
# The balancing of a ribbon category

The balanced braided categories `Canon.BalancedBraided` are the official ones,
`CategoryTheory.BalancedCategory`, whose additional axiom on the twist of the unit follows from the
others.  A ribbon category is balanced by its twist, in both versions.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.BalancedRibbon

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A balancing in the proof's sense is the same as an official one: both are a natural twist that
satisfies the balance equation. -/
def balancedEquiv : Canon.BalancedBraided C ≃ BalancedCategory C where
  toFun B :=
    { twist := B.twist
      twist_naturality := B.twist_naturality
      twist_tensor := B.twist_tensor }
  invFun B :=
    { twist := B.twist
      twist_naturality := B.twist_naturality
      twist_tensor := B.twist_tensor }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding balancings have the same twist. -/
theorem twist_balancedEquiv (B : Canon.BalancedBraided C) (X : C) :
    (balancedEquiv C B).twist X = B.twist X :=
  rfl

/-- **The balancing of a ribbon category.**  For corresponding ribbon structures the balancings of
the two versions correspond. -/
theorem balancedEquiv_ofRibbon [RightRigidCategory C] (R : Canon.RibbonCategory C) :
    balancedEquiv C (Canon.BalancedBraided.ofRibbon C) =
      (CanonicalPivotal.ribbonCategoryEquiv C R).toBalancedCategory :=
  rfl

end Published3.Links.BalancedRibbon
