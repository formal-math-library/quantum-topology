/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant

/-!
# Invertible edges and completions of Segal spaces

The space of invertible edges `Canon.SimplicialSpace.invertibleEdges` of a simplicial space with
Kan levels is `HigherCat.invSpace`. A completion of an n-fold Segal space by the universal
property, `Canon.MultiSimplicialSpace.IsCompletion`, is the same as a Dwyer–Kan equivalence to a
complete one, `HigherCat.IsCompletion`.

## Main statements

* `Published3.Links.Completion.invertibleEdges_eq_invSpace`
* `Published3.Links.Completion.isCompletion_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published3.Links.Completion

/-- The two spaces of invertible edges of a simplicial space with Kan levels are equal. -/
theorem invertibleEdges_eq_invSpace {X : SimplicialObject SSet.{u}}
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) :
    Canon.SimplicialSpace.invertibleEdges X = HigherCat.invSpace X :=
  HigherCat.Bridge.invertibleEdges_eq hX

variable {n : ℕ} {X Y : HigherCat.NUpleSimplicialSpace.{u} n}

/-- A map of n-uple simplicial spaces with Kan levels has the universal property of a completion
exactly when it is a Dwyer–Kan equivalence from an n-fold Segal space to a complete one. -/
theorem isCompletion_iff_of_kan (i : X ⟶ Y) (kX : ∀ K, SSet.KanComplex (X.obj K)) :
    Canon.MultiSimplicialSpace.IsCompletion i ↔ HigherCat.IsCompletion i := by
  refine ⟨fun h => ⟨HigherCat.Bridge.isNFoldSegal_of_canon h.isNFold,
    HigherCat.Bridge.isCompleteNFoldSegal_of_canon h.isComplete,
    HigherCat.isDwyerKanEquivalence_of_universal h⟩, fun h => ?_⟩
  exact ⟨HigherCat.Bridge.canon_isNFoldSegalSpace h.1 kX,
    HigherCat.Bridge.canon_isCompleteNFoldSegalSpace h.2.1, fun Z hZ hZ' =>
      HigherCat.Bridge.isWeakEquivalence_precomp_of_isCompletion_of_kan h kX
        (fun K => h.2.1.2.1 K.unop) hZ hZ'⟩

/-- In at least one direction the two notions of completion agree: the Segal condition makes the
levels Kan complexes. -/
theorem isCompletion_iff {X Y : HigherCat.NUpleSimplicialSpace.{u} (n + 1)} (i : X ⟶ Y) :
    Canon.MultiSimplicialSpace.IsCompletion i ↔ HigherCat.IsCompletion i :=
  ⟨fun h => (isCompletion_iff_of_kan i h.isNFold.isKan).1 h, fun h =>
    (isCompletion_iff_of_kan i fun K => h.1.1.kanComplex_obj 0 K.unop).2 h⟩

end Published3.Links.Completion
