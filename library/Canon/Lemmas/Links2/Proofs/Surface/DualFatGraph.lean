import Canon.Lemmas.Links2.Proofs.Surface.FatGraph
import Canon.Lemmas.Surface.FatGraph.TriangulationGraph
import Canon.Published2.FatGraph.Triangulation

/-!
# The fat graph dual to an ideal triangulation

The proofs and the official library attach the same fat graph to an ideal triangulation without
boundary edges.  Officially its plaquettes, which contain the vertices of the triangulation, are
marked, while the fat graphs of the proofs have marked vertices only, and this one has none.

## Main statements

* `Published2.Links.SurfaceFatGraph.exists_ofTriangulation_equiv`: the dual fat graphs agree.
-/

open Equiv.Perm

namespace Published2.Links.SurfaceFatGraph

variable {S E : Type*} [TopologicalSpace S] {F : Type} (T : Surface.IdealTriangulation S F E)
  (hT : ∀ e, ¬ T.IsBoundaryEdge e)

/-- **The dual fat graphs agree**: the fat graph that the proofs attach to an ideal triangulation
without boundary edges has the links, the reversal and the rotation of the official one, and its
vertices are those of the official one, the triangles.  It has no marked vertices, and officially
all plaquettes are marked. -/
theorem exists_ofTriangulation_equiv :
    let G := Surface.FatGraph.ofTriangulation T hT
    let Γ := FatGraph.ofTriangulation T hT
    (toFatGraph G).reverse = Γ.reverse ∧ (toFatGraph G).next = Γ.next ∧
      (∃ ν : F ≃ Quotient (SameCycle.setoid G.σ), ∀ p, ν (Γ.target p) = (toFatGraph G).target p) ∧
      G.marked = ∅ ∧ Γ.marked = Set.univ := by
  intro G Γ
  refine ⟨funext fun p => ?_, Equiv.ext fun ⟨f, k⟩ => Prod.ext rfl ?_, ?_, rfl, rfl⟩
  · have h := (FatGraph.existsUnique_side T hT p).choose_spec.1
    exact (Surface.IdealTriangulation.eq_otherSide hT h.1 h.2).symm
  · exact (by decide : ∀ k : Fin 3, k + 2 = k - 1) k
  · refine ⟨Equiv.ofBijective (fun f => Quotient.mk (SameCycle.setoid G.σ) (f, (0 : Fin 3)))
      ⟨fun f g h => ?_, fun x => ?_⟩, fun p => ?_⟩
    · exact Surface.FatGraph.ofTriangulation_sameVertex.1 (Quotient.exact h)
    · obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      exact ⟨p.1, Quotient.sound (Surface.FatGraph.ofTriangulation_sameVertex.2 rfl)⟩
    · exact Quotient.sound (Surface.FatGraph.ofTriangulation_sameVertex.2 rfl)

end Published2.Links.SurfaceFatGraph
