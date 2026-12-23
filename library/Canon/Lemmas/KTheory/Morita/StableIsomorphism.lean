/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.BimoduleComparison
import Canon.Lemmas.KTheory.Morita.OfEquivalence

/-!
# Morita equivalence and stable isomorphism

Two equivariant bundles of algebras of compact operators over a compact space are Morita equivalent,
by a bimodule of their algebras of sections, exactly when they are isomorphic after the tensor
product with the compact operators of one representation of the group.

## Main results

* `KTheory.CompactOperatorBundle.nonempty_moritaEquivalence_iff_bimodule`: this comparison.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- **Morita equivalence of bundles of algebras.**  Two equivariant bundles of algebras of compact
operators over a compact Hausdorff space have an equivariant Morita bimodule exactly when they are
stably isomorphic. -/
theorem nonempty_moritaEquivalence_iff_bimodule :
    Nonempty (MoritaEquivalence σ τ) ↔ Nonempty (MoritaBimodule σ τ) :=
  ⟨fun ⟨e⟩ => e.nonempty_moritaBimodule, fun ⟨E⟩ => E.nonempty_moritaEquivalence⟩

end KTheory.CompactOperatorBundle
