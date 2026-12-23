/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PontryaginProduct
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Associator

/-!
# Triple products on a simply connected group

## Main results

* `KTheory.MultiplicationIso.isAssociative`: on a compact, simply connected group every isomorphism
  over the multiplication is compatible with triple products.
-/

namespace KTheory.MultiplicationIso

/-- On a compact, simply connected group every isomorphism over the multiplication is compatible with
triple products. -/
theorem isAssociative {G H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
    (μ : MultiplicationIso τ) : μ.IsAssociative := by
  obtain ⟨W, hW, hf, hn, hg, -⟩ := FurtherNotions.MultiplicationIso.exists_associator μ
  exact ⟨W, hW, hf, hn, hg⟩

end KTheory.MultiplicationIso
