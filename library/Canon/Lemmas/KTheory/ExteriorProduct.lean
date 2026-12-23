/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.TwistedMaps

/-!
# The value of the exterior product of twisted `K`-groups

The exterior product of two classes is their product in the algebra that the sections of the three
twistings generate.

## Main results

* `KTheory.isProductAlong_productAlong`: the product for algebras without unit.
* `KTheory.CompactOperatorBundle.Pairing.isProduct_exteriorProduct`: the value is a product.
-/

open scoped TensorProduct

namespace KTheory

/-- The product of two classes of algebras without unit comes from a class over their tensor
product that becomes the product over the algebras with a unit adjoined. -/
theorem isProductAlong_productAlong {A B C G : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B]
    [SMulCommClass ℂ B B] [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
    [Group G] [TopologicalSpace G] {α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A)}
    {β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B)}
    {γ : G →* (Unitization ℂ C →ₐ[ℂ] Unitization ℂ C)} {a : G → A →ₙₐ[ℂ] A} {b : G → B →ₙₐ[ℂ] B}
    {c : G → C →ₙₐ[ℂ] C} (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) (hc : ∀ g z, γ g (z : C) = (c g z : C))
    (m : A ⊗[ℂ] B →ₙₐ[ℂ] C) (hm : ∀ g x y, m (a g x ⊗ₜ b g y) = c g (m (x ⊗ₜ y)))
    (x : nonUnitalK0 ha) (y : nonUnitalK0 hb) :
    IsProductAlong α β γ m x.1 y.1 (productAlong ha hb hc m hm x y).1 :=
  ⟨_, tensorInclusion_action ha hb, _, (nonUnitalCross ha hb x y).1,
    AddMonoidHom.apply_ofInjective_symm (injective_tensorK0 ha hb) _, rfl⟩

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- The value of the exterior product at two classes is a product of them. -/
theorem isProduct_exteriorProduct (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) (x : τ₁.twistedK)
    (y : τ₂.twistedK) : μ.IsProduct x.1 y.1 (μ.exteriorProduct hf x y).1 := by
  rw [exteriorProduct]
  exact μ.isProduct_of_isProductAlong hf (Classical.choose_spec (μ.exists_sectionProduct hf)) x.2
    y.2 (isProductAlong_productAlong τ₁.action_inr τ₂.action_inr τ.action_inr _ _ x y)

end CompactOperatorBundle.Pairing

end KTheory
