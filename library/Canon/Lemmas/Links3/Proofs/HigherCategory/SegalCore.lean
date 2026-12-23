/-
The core of a complete n-uple Segal space is its underlying n-fold Segal space.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingComparison
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core

/-!
# The core of a complete n-uple Segal space

The core of an `n`-uple simplicial space `X` is the union of the components of its levels that are
degenerate in all the directions after a vanishing index.  The official underlying `n`-fold Segal
space of `X` is built from homotopy fibre products instead, one direction at a time, and comes with
a natural map to `X`.  For a complete `n`-uple Segal space that map factors through the core by a
levelwise weak equivalence.

## Main results

* `Published3.Links.SegalCore.exists_hom_core`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace (core coreι)

namespace Published3.Links.SegalCore

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n}

/-- **The core.** For an injectively fibrant `n`-uple Segal space `X` that is complete in every
direction, the natural map from the official underlying `n`-fold Segal space to `X` is a levelwise
weak equivalence to the core of `X`, followed by the inclusion. -/
theorem exists_hom_core (fX : Canon.IsInjectivelyFibrant X)
    (hX : ∀ i K, IsCompleteSegalSpace (X.slice i K)) :
    ∃ e : (underlyingSegal n).obj X ⟶ core X, e ≫ coreι X = (underlyingSegalCounit n).app X ∧
      ∀ K, HigherCat.IsWeakEquivalence (e.app K) := by
  have kX := fX.kanComplex_obj
  have cX : ∀ i k, (Canon.MultiSimplicialSpace.direction X i k).IsCompleteSegalSpace :=
    fun i k => canon_isCompleteSegalSpace (hX i k)
  have sC : IsNFoldSegal (core X) := isNFoldSegal_of_canon
    (Canon.MultiSimplicialSpace.isCompleteNFoldSegalSpace_core cX fX).toIsNFoldSegalSpace
  have fC := Canon.MultiSimplicialSpace.isInjectivelyFibrant_core fX
  obtain ⟨e, he⟩ := Canon.MultiSimplicialSpace.exists_comp_coreι_of_nFold X
    (canon_isNFoldSegalSpace (isNFoldSegal_underlyingSegal n X kX fun i K => (hX i K).1)
      (kanComplex_underlyingSegal_obj n X kX)) ((underlyingSegalCounit n).app X)
  refine ⟨e, he, fun K => ?_⟩
  -- the counit of the core
  have h : (underlyingSegal n).map (coreι X) ≫ e = (underlyingSegalCounit n).app (core X) := by
    rw [← cancel_mono (coreι X), Category.assoc, he]
    exact (underlyingSegalCounit n).naturality (coreι X)
  have h₁ := isWeakEquivalence_underlyingSegalCounit_app_app n (core X) fC.kanComplex_obj sC.2 K
  have h₂ := isWeakEquivalence_underlyingSegal_map_counit_app n X kX K
  rw [← h, NatTrans.comp_app] at h₁
  rw [← he, Functor.map_comp, NatTrans.comp_app] at h₂
  exact HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_comp_of_comp h₂ h₁) h₂) h₁

end Published3.Links.SegalCore
