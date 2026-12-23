/-
Two definitions of the derived neighbourhood of a set of vertices.
-/
import Canon.Lemmas.Triangulation.Superlevel
import Canon.Published.SimplicialComplex.DerivedNeighbourhood

/-!
# The derived neighbourhood of a set of vertices

`TriangulationB.derivedNeighbourhood` and `Published.SimplicialComplex.derivedNeighbourhood` are the
complex of the chains of simplices that meet a given set of vertices. The first one is defined for
the complexes in which every point of the type is a vertex, the second one for all complexes. They
are equal where both are defined.

## Main statements

* `Published.Links.DerivedNeighbourhood.derivedNeighbourhood_eq`: the two complexes are equal.
-/

namespace Published.Links.DerivedNeighbourhood

variable {ι : Type*}

/-- **The derived neighbourhoods agree.** For a simplicial complex `K` in which every element of
`ι` is a vertex and a set `s` of vertices, `TriangulationB.derivedNeighbourhood K s` is the complex
`Published.SimplicialComplex.derivedNeighbourhood` of `K` and `s`. -/
theorem derivedNeighbourhood_eq (K : AbstractSimplicialComplex ι) (s : Set ι) :
    TriangulationB.derivedNeighbourhood K s =
      SimplicialComplex.derivedNeighbourhood K.toPreAbstractSimplicialComplex s := by
  have hchain (c : Finset (Finset ι)) : (∀ σ ∈ c, ∀ τ ∈ c, σ ⊆ τ ∨ τ ⊆ σ) ↔
      IsChain (· ⊆ ·) (c : Set (Finset ι)) :=
    ⟨fun h σ hσ τ hτ _ => h σ hσ τ hτ, fun h σ hσ τ hτ => h.total hσ hτ⟩
  ext c
  change (_ ∧ _ ∧ _) ↔ ((_ ∧ _ ∧ _) ∧ _)
  rw [hchain, forall₂_and]
  tauto

end Published.Links.DerivedNeighbourhood
