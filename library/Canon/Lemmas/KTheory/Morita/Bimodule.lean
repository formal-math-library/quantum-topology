/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.SectionsStar
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Equivariant Morita bimodules

The sections of a bundle of algebras of compact operators form a `C^*`-algebra.  A Morita bimodule
for two such bundles over one space is an imprimitivity bimodule, in the sense of Rieffel, of their
algebras of sections, on which the group acts and the functions on the space act alike from both
sides.

## Main definitions

* `KTheory.CompactOperatorBundle.MoritaBimodule`: equivariant Morita bimodules.
-/

noncomputable section

open MulOpposite

namespace KTheory.CompactOperatorBundle

variable {G X H₁ H₂ P₁ P₂ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂]

/-- The order of the `C^*`-algebra of sections: a section is positive if its values are. -/
instance (σ : CompactOperatorBundle G X H₁ P₁) : PartialOrder σ.Sections :=
  PartialOrder.lift (fun f => (f : P₁ → H₁ →L[ℂ] H₁)) DFunLike.coe_injective

/-- A **Morita bimodule** of two equivariant bundles `σ` and `τ` of algebras of compact operators
over `X`: an equivariant imprimitivity bimodule, over `X`, of their `C^*`-algebras of sections
vanishing at infinity.

It is a Hilbert module over the sections of `σ`, which act from the left, and over those of `τ`,
which act from the right, with inner products `_A⟪x, y⟫ = inner y x` and `⟪x, y⟫_B = inner x y`, for
which `_A⟪x, y⟫ z = x ⟪y, z⟫_B`; the inner products span dense subspaces of both algebras.  The
group acts continuously and preserves both inner products.  The functions on `X` act alike from both
sides. -/
structure MoritaBimodule (σ : CompactOperatorBundle G X H₁ P₁)
    (τ : CompactOperatorBundle G X H₂ P₂) where
  /-- The elements. -/
  Carrier : Type
  /-- Their norm. -/
  [normedAddCommGroup : NormedAddCommGroup Carrier]
  /-- Multiplication by complex numbers. -/
  [normedSpace : NormedSpace ℂ Carrier]
  /-- The bimodule is complete. -/
  [completeSpace : CompleteSpace Carrier]
  /-- The action of the sections of `σ` from the left. -/
  [smulLeft : SMul σ.Sections Carrier]
  /-- The action of the sections of `τ` from the right. -/
  [smulRight : SMul τ.Sectionsᵐᵒᵖ Carrier]
  /-- The bimodule is a Hilbert module over the sections of `σ`. -/
  [moduleLeft : CStarModule σ.Sections Carrier]
  /-- It is a Hilbert module over the sections of `τ`. -/
  [moduleRight : CStarModule τ.Sectionsᵐᵒᵖ Carrier]
  /-- The two inner products are compatible. -/
  inner_smul : ∀ x y z : Carrier,
    inner σ.Sections y x • z = inner τ.Sectionsᵐᵒᵖ y z • x
  /-- The inner products with values in the sections of `σ` have dense span. -/
  dense_left : Dense (Submodule.span ℂ
    (Set.range fun q : Carrier × Carrier => inner σ.Sections q.1 q.2) : Set σ.Sections)
  /-- Those with values in the sections of `τ` have dense span. -/
  dense_right : Dense (Submodule.span ℂ
    (Set.range fun q : Carrier × Carrier => unop (inner τ.Sectionsᵐᵒᵖ q.1 q.2)) : Set τ.Sections)
  /-- The functions on `X` act alike from both sides. -/
  central : ∀ (f : C(X, ℂ)) (a a' : σ.Sections) (b b' : τ.Sections) (x : Carrier),
    (∀ p, a' p = f (σ.proj p) • a p) → (∀ q, b' q = f (τ.proj q) • b q) →
      a' • op b • x = a • op b' • x
  /-- The action of the group. -/
  [mulAction : MulAction G Carrier]
  /-- It is continuous. -/
  [continuousSMul : ContinuousSMul G Carrier]
  /-- It preserves the inner product with values in the sections of `σ`. -/
  inner_translate_left : ∀ (g : G) (x y : Carrier),
    inner σ.Sections (g • x) (g • y) = σ.sectionsTranslate g (inner σ.Sections x y)
  /-- It preserves the inner product with values in the sections of `τ`. -/
  inner_translate_right : ∀ (g : G) (x y : Carrier), unop (inner τ.Sectionsᵐᵒᵖ (g • x) (g • y)) =
    τ.sectionsTranslate g (unop (inner τ.Sectionsᵐᵒᵖ x y))

end KTheory.CompactOperatorBundle
