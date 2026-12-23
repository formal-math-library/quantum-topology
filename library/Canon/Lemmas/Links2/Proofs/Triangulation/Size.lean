/-
The simplices of a dimension and the number of tetrahedra: notions of the proofs, official ones.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.Simplex
import Canon.Published2.Triangulation.Size

/-!
# The simplices of a triangulation in one dimension

The proofs collect the simplices of dimension `k` of a triangulation in a finite set of sets of
vertices; officially a `k`-simplex of a simplicial complex is a structure.  The members of the
former are the vertex sets of the latter, so that both count the same number of tetrahedra.

## Main results

* `Published2.Links.Triangulation.simplicesOfDimEquiv`: the two notions of a `k`-simplex.
* `Published2.Links.Triangulation.mem_simplicesOfDim_iff`: the same, as sets of vertices.
* `Published2.Links.Triangulation.numTetrahedra_equiv`: the two numbers of tetrahedra.
-/

namespace Published2.Links.Triangulation

variable {X : Type*} [TopologicalSpace X]

/-- **The simplices of dimension `k`.**  In every triangulation and for every `k`, a finite set of
vertices belongs to the simplices of dimension `k` of the proofs exactly if it is the set of
vertices of an official `k`-simplex of the simplicial complex. -/
theorem mem_simplicesOfDim_iff (T : Canon.Triangulation X) (k : ℕ)
    (s : Finset (Fin T.numVertices)) :
    s ∈ T.simplicesOfDim k ↔ ∃ σ : (equiv T).complex.Simplex k, σ.vertices = s := by
  simp only [Canon.Triangulation.simplicesOfDim, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨⟨s, h.1, h.2⟩, rfl⟩, fun ⟨σ, h⟩ => h ▸ ⟨σ.mem, σ.card_eq⟩⟩

/-- The simplices of dimension `k` of the proofs correspond one to one to the official
`k`-simplices, a simplex to its set of vertices. -/
noncomputable def simplicesOfDimEquiv (T : Canon.Triangulation X) (k : ℕ) :
    (equiv T).complex.Simplex k ≃ T.simplicesOfDim k :=
  .ofBijective (fun σ => ⟨σ.vertices, (mem_simplicesOfDim_iff T k _).2 ⟨σ, rfl⟩⟩)
    ⟨fun _ _ h => AbstractSimplicialComplex.Simplex.ext (Subtype.ext_iff.1 h),
      fun s => ((mem_simplicesOfDim_iff T k _).1 s.2).imp fun _ h => Subtype.ext h⟩

/-- **The number of tetrahedra.**  For every triangulation the number of tetrahedra that the proofs
use is the official one. -/
theorem numTetrahedra_equiv (T : Canon.Triangulation X) :
    Published2.Triangulation.numTetrahedra (equiv T) = T.numTetrahedra := by
  rw [Published2.Triangulation.numTetrahedra, Nat.card_congr (simplicesOfDimEquiv T 3),
    Nat.card_eq_fintype_card, Fintype.card_coe, Canon.Triangulation.numTetrahedra]

end Published2.Links.Triangulation
