/-
The join of two finite complexes: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.FiniteComplex.Complex
import Canon.Lemmas.Links3.SimplicialComplex.Join

/-!
# The join of two complexes

The proofs join two complexes with the empty simplex by forming all unions of a member of one with a
member of the other, `Canon.Stellar.join`.  The official join of abstract simplicial complexes is
`Published3.join`.  They agree for all complexes, up to the empty simplex.

## Main results

* `Published2.Links.FiniteComplex.join_eq`: the joins agree for any two complexes.
* `Published2.Links.FiniteComplex.complexEquiv_join`: the same under the correspondence of the two
  kinds of finite complexes.
-/

open Set

namespace Published2.Links.FiniteComplex

variable {U : Type*} [DecidableEq U]

/-- **The join.**  For any two abstract simplicial complexes, the join in the sense of the proofs of
their simplices and the empty simplex consists of the simplices of the official join and the empty
simplex. -/
theorem join_eq (K L : PreAbstractSimplicialComplex U) :
    Canon.Stellar.join (insert ∅ K.faces) (insert ∅ L.faces) =
      insert ∅ (Published3.join K L).faces := by
  ext u
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    obtain h | h := (s ∪ t).eq_empty_or_nonempty
    · exact Or.inl h
    · exact Or.inr (Published3.mem_join_iff.2 ⟨h, s, t, hs, ht, rfl⟩)
  · rintro (rfl | h)
    · exact ⟨∅, mem_insert _ _, ∅, mem_insert _ _, Finset.empty_union ∅⟩
    · obtain ⟨-, s, t, hs, ht, rfl⟩ := Published3.mem_join_iff.1 h
      exact ⟨s, hs, t, ht, rfl⟩

/-- Under the correspondence of the finite complexes of the proofs with the finite abstract
simplicial complexes, the joins correspond. -/
theorem complexEquiv_join {A B : Set (Finset U)} (hA : Canon.Stellar.IsComplex A)
    (hB : Canon.Stellar.IsComplex B) :
    (complexEquiv ⟨Canon.Stellar.join A B, hA.join hB⟩).1 =
      Published3.join (complexEquiv ⟨A, hA⟩).1 (complexEquiv ⟨B, hB⟩).1 := by
  have h (C : {A : Set (Finset U) // Canon.Stellar.IsComplex A}) :
      insert ∅ (complexEquiv C).1.faces = C.1 :=
    congrArg Subtype.val (complexEquiv.symm_apply_apply C)
  have hj := join_eq (complexEquiv ⟨A, hA⟩).1 (complexEquiv ⟨B, hB⟩).1
  rw [h, h] at hj
  refine PreAbstractSimplicialComplex.ext (Set.ext fun u => ⟨fun ⟨hu, h⟩ => ?_, fun hu =>
    ⟨((Published3.join _ _).isRelLowerSet_faces hu).1, hj.ge (Or.inr hu)⟩⟩)
  exact (hj.le h).resolve_left hu.ne_empty

end Published2.Links.FiniteComplex
