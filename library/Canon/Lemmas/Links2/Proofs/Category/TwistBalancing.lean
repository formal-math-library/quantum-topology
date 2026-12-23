import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Cocone
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.TensorCat.Balancing

/-!
# Balanced structures from twists

The proofs turn an automorphism of the identity functor that satisfies the balancing axiom into a
balanced structure of a braided monoidal category. The official balancings are these automorphisms
themselves, and every balanced structure of the proofs comes from exactly one of them.
-/

universe v u

open CategoryTheory MonoidalCategory FactorizationHomology.Bridge

namespace Published2.Links.Category

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The official balancings of a braided monoidal category correspond one to one to the balanced
structures of the proofs: a balancing gives the structure that the proofs build from its twist. -/
def balancingEquiv : TensorCat.Balancing A ≃ Canon.BalancedBraided A where
  toFun b := HalfPlane.balancedOfTwist b.twist b.twist_tensor
  invFun h :=
    { twist := NatIso.ofComponents h.twist h.twist_naturality
      twist_tensor := h.twist_tensor
      twist_unit := BalancedCategory.twist_unit_of_tensor h.twist h.twist_naturality
        h.twist_tensor }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The balanced structure that the proofs build from a twist is the official balancing** with
this twist: a natural automorphism satisfies the balancing axiom exactly if it is the twist of an
official balancing, and then the two structures correspond. -/
theorem isTwist_iff_exists_balancing (θ : 𝟭 A ≅ 𝟭 A) :
    TensorCat.IsTwist θ ↔ ∃ b : TensorCat.Balancing A, b.twist = θ ∧
      ∀ h : TensorCat.IsTwist θ, balancingEquiv b = HalfPlane.balancedOfTwist θ h := by
  refine ⟨fun h => ⟨balancingEquiv.symm (HalfPlane.balancedOfTwist θ h), rfl, fun _ => rfl⟩, ?_⟩
  rintro ⟨b, rfl, -⟩
  exact b.twist_tensor

end Published2.Links.Category
