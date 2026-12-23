/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Product
import Canon.Lemmas.KTheory.Sections.Norm

/-!
# The algebra of products over the Banach algebras of sections

The maps of the sections to the algebra of products, and the exterior product, for the algebras of
sections with their norms.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.isProduct_iff`: the exterior product as the product of a
  commuting pair.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [IsTopologicalGroup G] [CompactSpace G]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

/-- The sections of the first factor in the algebra of products. -/
def leftMap : Unitization ℂ τ₁.Sections →ₐ[ℂ] μ.productAlgebra :=
  μ.commutingMaps.left

/-- The sections of the target in the algebra of products. -/
def sectionsMap : Unitization ℂ τ.Sections →ₐ[ℂ] μ.productAlgebra :=
  μ.targetMap

/-- The sections of the two factors are a commuting pair. -/
theorem isCommutingPair_leftMap : IsCommutingPair τ₁.sectionsAction.unitAction τ₂.action
    μ.productAction μ.leftMap μ.commutingMaps.right :=
  μ.commutingMaps.isCommutingPair

/-- The sections of the target map equivariantly. -/
theorem sectionsMap_unitAction (g : G) (x : Unitization ℂ τ.Sections) :
    μ.sectionsMap (τ.sectionsAction.unitAction g x) = μ.productAction g (μ.sectionsMap x) :=
  μ.targetMap_action g x

/-- **The exterior product as the product of a commuting pair.** -/
theorem isProduct_iff (hf : IsHomeomorph f.1) {x : equivariantK0 τ₁.action}
    (hx : τ₁.augmentation x = 0) {y : equivariantK0 τ₂.action} (hy : τ₂.augmentation y = 0)
    (z : equivariantK0 τ.sectionsAction.unitAction) :
    μ.IsProduct x y z ↔ k0Product μ.isCommutingPair_leftMap x y =
      equivariantK0.map μ.sectionsMap μ.sectionsMap_unitAction z := by
  have h : equivariantK0.cross μ.commutingMaps x y = k0Product μ.isCommutingPair_leftMap x y :=
    μ.commutingMaps.cross_eq_k0Product x y
  rw [← h]
  exact ⟨fun h => h.map_eq_cross.symm, fun h => μ.isProduct_of_map_eq hf hx hy h.symm⟩

/-- The twisted classes are the classes of rank zero of the sections with their norm. -/
theorem _root_.KTheory.CompactOperatorBundle.exists_sectionsAction_k0_eq
    {z : equivariantK0 τ.action} (hz : z ∈ τ.twistedK) :
    ∃ z' : τ.sectionsAction.k0, z'.1 = z :=
  ⟨τ.twistedKEquiv.symm ⟨z, hz⟩, rfl⟩

/-- **The group of the target embeds in that of the algebra of products.** -/
theorem eq_zero_of_map_sectionsMap_eq_zero (hf : IsHomeomorph f.1) {z : τ.sectionsAction.k0}
    (hz : equivariantK0.map μ.sectionsMap μ.sectionsMap_unitAction z = 0) : z = 0 := by
  have key : ∀ z : equivariantK0 τ.action, τ.augmentation z = 0 →
      equivariantK0.map μ.targetMap μ.targetMap_action z = 0 → z = 0 := fun z h₀ h =>
    (μ.isSplitPair hf).eq_zero_of_map_eq_zero h₀ h
  exact Subtype.ext (key z.1 z.2 hz)

end KTheory.CompactOperatorBundle.Pairing
