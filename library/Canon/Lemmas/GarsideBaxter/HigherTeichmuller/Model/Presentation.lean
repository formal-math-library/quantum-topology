/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.SymmetricWord

/-!
# The group of a closed surface in the symmetric presentation

The fundamental group of a closed surface of genus `g` is presented by the symmetric word of
`2g = n + 1` letters, the presentation that the symmetric polygon model represents.

## Main statements

* `GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_symmetricWord`: the
  isomorphism.
-/

open Surface

namespace GarsideBaxter.HigherTeichmuller

/-- **The group of a closed surface** is presented by the symmetric word of `n + 1 = 2g` letters. -/
theorem nonempty_fundamentalGroup_mulEquiv_symmetricWord {S : Type*} [TopologicalSpace S]
    {g n : ℕ} (hS : IsOfType S g 0 0) (hn : n + 1 = 2 * g) (x₀ : S) :
    Nonempty (FundamentalGroup S x₀ ≃*
      PresentedGroup {symmetricWord (FreeGroup.of : Fin (n + 1) → _)}) := by
  obtain ⟨e₀⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  obtain ⟨e₁⟩ := nonempty_presentedGroup_symmetricWord_mulEquiv g
  rw [hn]
  exact ⟨e₀.trans e₁.symm⟩

end GarsideBaxter.HigherTeichmuller
