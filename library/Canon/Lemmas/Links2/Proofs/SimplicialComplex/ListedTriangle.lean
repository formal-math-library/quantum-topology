import Canon.Published2.SimplicialComplex.Generated
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Coordinates

/-!
# The triangles of a listed surface

The proofs about the conjugacy problem write a triangulated surface as a list of faces, each of
them a list of labels. The triangles of the surface are the simplices with three vertices of the
simplicial complex that the listed faces generate.

## Main results

* `Published2.Links.SimplicialComplex.isTriangle_iff`: the triangles agree.
-/

namespace Published2.Links.SimplicialComplex

open Published2.SimplicialComplex

/-- For every list `c.2` of faces with labels up to `c.1`, the labels `t` span a triangle in the
sense of `NormalSurfaces.Conjugacy.IsTriangle` exactly when `t` is a simplex with three vertices of
the complex that the listed faces generate. -/
theorem isTriangle_iff (c : ℕ × List (List ℕ)) (t : Finset (Fin (c.1 + 1))) :
    NormalSurfaces.Conjugacy.IsTriangle c t ↔
      t ∈ generatedBy {s : Finset (Fin (c.1 + 1)) | ∃ l ∈ c.2, ∀ i, i ∈ s ↔ (i : ℕ) ∈ l} ∧
        t.card = 3 := by
  constructor
  · rintro ⟨ht, l, hl, htl⟩
    exact ⟨⟨Finset.card_pos.1 (by omega), Finset.univ.filter fun i => (i : ℕ) ∈ l,
      ⟨l, hl, fun i => by simp⟩, fun i hi => by simpa using htl i hi⟩, ht⟩
  · rintro ⟨⟨-, s, ⟨l, hl, hs⟩, hts⟩, ht⟩
    exact ⟨ht, l, hl, fun i hi => (hs i).1 (hts hi)⟩

end Published2.Links.SimplicialComplex
