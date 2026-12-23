/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Product

/-!
# The exterior product of twisted `K`-groups

A pairing of twistings over a homeomorphism, as the identity of `X₁ × X₂`, gives one biadditive
map of the twisted groups whose values are the exterior products.

## Main results

* `FurtherNotions.TwistedPairing.existsUnique_exteriorProduct`: the biadditive map.
-/

open KTheory CompactOperatorBundle

namespace FurtherNotions.TwistedPairing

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

/-- **The exterior product of the twisted groups**: exactly one map of the twisted groups takes two
classes to their product, and it is biadditive. -/
theorem existsUnique_exteriorProduct (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) :
    ∃! m : τ₁.twistedK →+ τ₂.twistedK →+ τ.twistedK,
      ∀ (x : τ₁.twistedK) (y : τ₂.twistedK),
        μ.IsProduct (x : equivariantK0 τ₁.action) (y : equivariantK0 τ₂.action) (m x y) := by
  have h : ∀ (x : τ₁.twistedK) (y : τ₂.twistedK), ∃ z : τ.twistedK,
      μ.IsProduct (x : equivariantK0 τ₁.action) (y : equivariantK0 τ₂.action) z := fun x y => by
    obtain ⟨z, hz, -⟩ := μ.existsUnique_isProduct hf x.2 y.2
    exact ⟨⟨z, hz.augmentation_product⟩, hz⟩
  choose m hm using h
  have hu : ∀ {x : τ₁.twistedK} {y : τ₂.twistedK} {z : τ.twistedK},
      μ.IsProduct (x : equivariantK0 τ₁.action) (y : equivariantK0 τ₂.action) z → m x y = z :=
    fun {x y z} hz => Subtype.ext ((hm x y).unique hz)
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (m x) fun y y' =>
    hu ((hm x y).add_right (hm x y'))) fun x x' => AddMonoidHom.ext fun y =>
      hu ((hm x y).add_left (hm x' y)), hm, fun m' hm' => ?_⟩
  exact AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => (hu (hm' x y)).symm

end FurtherNotions.TwistedPairing
