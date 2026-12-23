import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Other.Proofs.Category.BalancedBraided

/-!
# Balanced braided categories: the proofs' version and the official one

A balancing of a braided monoidal category is a natural family of automorphisms whose value at a
tensor product is the double braiding followed by the values at the factors. The official version
also lists that the twist of the unit object is the identity, which follows from the rest. So the
balancings are the same in both versions.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.Category

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The balancings of a braided monoidal category in the sense of the proofs correspond one to one
to the official ones, with the same twists. -/
def balancedBraidedEquiv : Canon.BalancedBraided C ≃ BalancedCategory C where
  toFun h :=
    { twist := h.twist
      twist_naturality := h.twist_naturality
      twist_tensor := h.twist_tensor }
  invFun h :=
    { twist := h.twist
      twist_naturality := h.twist_naturality
      twist_tensor := h.twist_tensor }

variable {C}

/-- The correspondence of balancings keeps the twist of every object. -/
theorem balancedBraidedEquiv_twist (h : Canon.BalancedBraided C) (X : C) :
    (balancedBraidedEquiv C h).twist X = h.twist X :=
  rfl

/-- A family of automorphisms is the twist of a balancing in the sense of the proofs exactly if it
is the twist of an official one. -/
theorem exists_balancedBraided_iff (θ : ∀ X : C, X ≅ X) :
    (∃ h : Canon.BalancedBraided C, h.twist = θ) ↔ ∃ h : BalancedCategory C, h.twist = θ :=
  (balancedBraidedEquiv C).exists_congr fun _ => Iff.rfl

end Published2.Links.Category
