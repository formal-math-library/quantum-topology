import Canon.Lemmas.SharedLemmasB.Proofs.StandardLattice
import Canon.Lemmas.LambdaLattice.StandardIso

/-!
# Isomorphisms of standard λ-lattices

The standard λ-lattices of the proofs, `Canon.Subfactor.StandardLambdaLattice`, and the official
ones, `StandardLambdaLattice`, are the same objects: `LambdaLattice.toOther` forgets the conditional
expectations and `SharedLemmasB.StandardLattice.ofOther` finds them again.  The proofs compare two of
them by a ⋆-isomorphism of the unions, the official definition by a compatible family of
⋆-isomorphisms of the algebras.

## Main results

* `Published2.Links.LambdaLattice.isIsomorphic_iff`: two lattices of the proofs are isomorphic
  exactly when the official ones have an isomorphism.
* `Published2.Links.LambdaLattice.toOther_isIsomorphic_iff`: the same, starting from two official
  lattices.
-/

namespace Published2.Links.LambdaLattice

open SharedLemmasB.StandardLattice (ofOther)

/-- Two official standard λ-lattices have an isomorphism exactly when the lattices of the proofs
that they give are isomorphic. -/
theorem toOther_isIsomorphic_iff {𝔄 𝔅 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] (A : StandardLambdaLattice 𝔄)
    (B : StandardLambdaLattice 𝔅) :
    (A.toLambdaLattice.toOther A.isStandard).IsIsomorphic
      (B.toLambdaLattice.toOther B.isStandard) ↔ Nonempty (A.Iso B) := by
  rw [StandardLambdaLattice.Iso.nonempty_iff_isomorphic]
  refine ⟨?_, LambdaLattice.toOther_isIsomorphic A.isStandard B.isStandard⟩
  rintro ⟨f, hf, he, htr⟩
  refine ⟨f, fun i j x => ⟨fun hx => ?_, fun hx => ?_⟩, fun
    | 0 => ?_
    | n + 1 => he n, htr⟩
  · exact (hf i j).subset ⟨x, hx, rfl⟩
  · obtain ⟨y, hy, hyx⟩ := (hf i j).superset hx
    exact f.injective hyx ▸ hy
  · rw [A.e_zero, B.e_zero, map_zero]

/-- Two standard λ-lattices of the proofs are isomorphic exactly when the official standard
λ-lattices that they are have an isomorphism. -/
theorem isIsomorphic_iff (L L' : Canon.Subfactor.StandardLambdaLattice) :
    L.IsIsomorphic L' ↔ Nonempty ((ofOther L).Iso (ofOther L')) := by
  rw [← toOther_isIsomorphic_iff, SharedLemmasB.StandardLattice.toOther_ofOther,
    SharedLemmasB.StandardLattice.toOther_ofOther]

end Published2.Links.LambdaLattice
