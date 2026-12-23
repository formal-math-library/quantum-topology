/-
Finite complexes with the empty simplex and Mathlib's abstract simplicial complexes.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.EdgeMove
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Finite complexes with the empty simplex

The proofs about stellar moves work with finite families of finite sets that contain all subsets of
their members and the empty set, `Canon.Stellar.IsComplex`.  A `PreAbstractSimplicialComplex` of
Mathlib leaves the empty simplex out and need not be finite.  Leaving out the empty set is a
bijection from the first onto the finite complexes among the second, and it keeps inclusions.

## Main results

* `Published2.Links.FiniteComplex.complexEquiv`: the bijection.
* `Published2.Links.FiniteComplex.isComplex_iff`: the complexes of the proofs are those of Mathlib
  that are finite, with the empty set added.
-/

open Set

namespace Published2.Links.FiniteComplex

variable {U : Type*}

/-- The nonempty members of a family of finite sets that contains all subsets of its members, as an
abstract simplicial complex. -/
def nonemptyMembers (A : Set (Finset U)) (hA : IsLowerSet A) : PreAbstractSimplicialComplex U where
  faces := {s | s.Nonempty ∧ s ∈ A}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hA hts hs.2⟩⟩

/-- A complex in the sense of the proofs contains all subsets of its members. -/
theorem isLowerSet {A : Set (Finset U)} (hA : Canon.Stellar.IsComplex A) : IsLowerSet A :=
  fun _ _ hts hs => hA.mono hs hts

/-- **Finite complexes.**  The complexes of the proofs and the finite abstract simplicial complexes
are the same up to the empty simplex: leaving it out is a bijection that keeps inclusions in both
directions. -/
def complexEquiv : {A : Set (Finset U) // Canon.Stellar.IsComplex A} ≃o
    {K : PreAbstractSimplicialComplex U // K.faces.Finite} where
  toFun A := ⟨nonemptyMembers A.1 (isLowerSet A.2), A.2.finite.subset fun _ hs => hs.2⟩
  invFun K := ⟨insert ∅ K.1.faces, K.2.insert ∅, mem_insert _ _, fun {s t} hs hts => by
    obtain rfl | ht := t.eq_empty_or_nonempty
    · exact mem_insert _ _
    · obtain rfl | hs := hs
      · exact absurd (Finset.subset_empty.1 hts) ht.ne_empty
      · exact Or.inr ((K.1.isRelLowerSet_faces hs).2 hts ht)⟩
  left_inv A := Subtype.ext <| Set.ext fun s => by
    obtain rfl | hs := s.eq_empty_or_nonempty
    · exact iff_of_true (mem_insert _ _) A.2.empty_mem
    · exact ⟨fun h => (h.resolve_left hs.ne_empty).2, fun h => Or.inr ⟨hs, h⟩⟩
  right_inv K := Subtype.ext <| PreAbstractSimplicialComplex.ext <| Set.ext fun s =>
    ⟨fun h => h.2.resolve_left h.1.ne_empty, fun h => ⟨(K.1.isRelLowerSet_faces h).1, Or.inr h⟩⟩
  map_rel_iff' {A B} := by
    refine ⟨fun h s hs => ?_, fun h s hs => ⟨hs.1, h hs.2⟩⟩
    obtain rfl | hs' := s.eq_empty_or_nonempty
    · exact B.2.empty_mem
    · exact (h ⟨hs', hs⟩ : s ∈ (nonemptyMembers B.1 (isLowerSet B.2)).faces).2

/-- A family of finite sets is a complex in the sense of the proofs exactly when it consists of the
empty set and the simplices of a finite abstract simplicial complex. -/
theorem isComplex_iff {A : Set (Finset U)} : Canon.Stellar.IsComplex A ↔
    ∃ K : PreAbstractSimplicialComplex U, K.faces.Finite ∧ A = insert ∅ K.faces := by
  refine ⟨fun hA => ⟨_, (complexEquiv ⟨A, hA⟩).2, ?_⟩, ?_⟩
  · exact congrArg Subtype.val (complexEquiv.symm_apply_apply ⟨A, hA⟩).symm
  · rintro ⟨K, hK, rfl⟩
    exact (complexEquiv.symm ⟨K, hK⟩).2

end Published2.Links.FiniteComplex
