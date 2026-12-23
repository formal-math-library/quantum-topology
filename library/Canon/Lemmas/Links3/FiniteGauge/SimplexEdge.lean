/-
The ends of an edge of a triangulation.
-/
import Canon.Lemmas.SimplicialComplex.OrderedFace
import Canon.Triangulation.Simplex

/-!
# The ends of an edge of a triangulation

* `Published3.SimplexEdge.vertex_zero`, `Published3.SimplexEdge.vertex_one`: the two ends of the
  edge with the vertices `a < b`, in the order of the triangulation.
* `Published3.SimplexEdge.eq_pair`: an edge is the set of its two ends.
-/

namespace Published3.SimplexEdge

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The first vertex of an edge with the vertices `a < b` is `a`. -/
theorem vertex_zero {e : T.Simplex 1} {a b : Fin T.numVertices} (he : e.1 = {a, b}) (h : a < b) :
    e.vertex 0 = a := by
  obtain ⟨e, h'⟩ := e
  obtain rfl : e = {a, b} := he
  exact Finset.orderEmbOfFin_eq_of_strictMono h'.2 (f := ![a, b]) (by simp [Fin.forall_fin_two])
    (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one, h]) 0

/-- The second vertex of an edge with the vertices `a < b` is `b`. -/
theorem vertex_one {e : T.Simplex 1} {a b : Fin T.numVertices} (he : e.1 = {a, b}) (h : a < b) :
    e.vertex 1 = b := by
  obtain ⟨e, h'⟩ := e
  obtain rfl : e = {a, b} := he
  exact Finset.orderEmbOfFin_eq_of_strictMono h'.2 (f := ![a, b]) (by simp [Fin.forall_fin_two])
    (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one, h]) 1

/-- An edge is the set of its two ends. -/
theorem eq_pair (e : T.Simplex 1) : e.1 = {e.vertex 0, e.vertex 1} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.orderEmbOfFin_mem _ _ _
    · rw [Finset.mem_singleton.1 hx]
      exact Finset.orderEmbOfFin_mem _ _ _
  · exact (e.2.2.trans (Finset.card_pair (e.vertex.strictMono Fin.zero_lt_one).ne).symm).le

end Published3.SimplexEdge
