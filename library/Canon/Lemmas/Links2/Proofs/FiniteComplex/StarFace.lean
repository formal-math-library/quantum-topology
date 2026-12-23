/-
Starring a face of a finite complex and the official stellar subdivision.
-/
import Canon.Bridge.Proofs.Stellar.StarFace
import Canon.Lemmas.Links2.Proofs.FiniteComplex.Complex
import Canon.SimplicialComplex.Stellar

/-!
# Starring a face

The proofs star a set `σ` of vertices of a finite complex at a new vertex `b` by
`Canon.Stellar.starFace σ b`.  The official stellar subdivision is
`PreAbstractSimplicialComplex.stellarSubdivisionB`.  Up to the empty simplex, which the first keeps
and the second leaves out, they give the same complex.

## Main results

* `Published2.Links.FiniteComplex.complexEquiv_starFace`: the two subdivisions agree.
-/

open Set

namespace Published2.Links.FiniteComplex

variable {U : Type*} [DecidableEq U] {A : Set (Finset U)}

/-- For every family that contains all subsets of its members, every set `σ` and every `b` that is
no vertex of the family, the nonempty members of the starred family are the simplices of the stellar
subdivision of its complex on `σ` at `b`. -/
theorem mem_stellarSubdivisionB_iff (hA : IsLowerSet A) {σ : Finset U} {b : U}
    (hb : b ∉ Canon.Stellar.verts A) {s : Finset U} :
    s ∈ ((nonemptyMembers A hA).stellarSubdivisionB σ b).faces ↔
      s.Nonempty ∧ s ∈ Canon.Stellar.starFace σ b A := by
  by_cases hbs : b ∈ s
  · have hs : s ∉ A := fun h => hb ⟨s, h, hbs⟩
    simp only [Canon.Stellar.starFace, mem_ofPred_eq, if_pos hbs]
    refine ⟨?_, fun ⟨_, hσ, h⟩ => Or.inr ⟨hbs, fun h' => hσ (h'.trans (Finset.erase_subset _ _)),
      ?_, h⟩⟩
    · rintro (⟨h, -⟩ | ⟨-, hσ, hne, h⟩)
      · exact absurd h.2 hs
      · have hbσ : b ∉ σ := fun h' => hb ⟨_, h, Finset.mem_union_right _ h'⟩
        exact ⟨⟨b, hbs⟩, fun h' => hσ (Finset.subset_erase.2 ⟨h', hbσ⟩), h⟩
    · refine Finset.Nonempty.mono Finset.subset_union_right ?_
      exact Finset.nonempty_iff_ne_empty.2 fun h' => hσ (h' ▸ Finset.empty_subset s)
  · simp only [Canon.Stellar.starFace, mem_ofPred_eq, if_neg hbs]
    refine ⟨?_, fun ⟨hne, hσ, h⟩ => Or.inl ⟨⟨hne, h⟩, hσ⟩⟩
    rintro (⟨h, hσ⟩ | ⟨h, -⟩)
    · exact ⟨h.1, hσ, h.2⟩
    · exact absurd h hbs

/-- **Starring a face.**  For every finite complex `A`, every nonempty set `σ` and every `b` that is
no vertex of `A`, starring `σ` at `b` in the sense of the proofs is the official stellar subdivision
on `σ` with new vertex `b`, under the correspondence of the two kinds of complexes. -/
theorem complexEquiv_starFace (hA : Canon.Stellar.IsComplex A) {σ : Finset U} (hσ : σ.Nonempty)
    {b : U} (hb : b ∉ Canon.Stellar.verts A) :
    (complexEquiv ⟨Canon.Stellar.starFace σ b A, hA.starFace hσ⟩).1 =
      (complexEquiv ⟨A, hA⟩).1.stellarSubdivisionB σ b :=
  PreAbstractSimplicialComplex.ext <| Set.ext fun _ =>
    (mem_stellarSubdivisionB_iff (isLowerSet hA) hb).symm

end Published2.Links.FiniteComplex
