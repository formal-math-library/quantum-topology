/-
Finite multigraphs as lists of pairs of vertices.
-/
import Canon.Graph.EdgeList

/-!
# Finite multigraphs as lists of pairs

## Main results

* `Graph.Code.exists_isLink_toGraph_iff`: with its vertices and edges numbered in any way, a finite
  multigraph is the graph of a list of pairs of vertices.
-/

namespace Graph.Code

/-- **A finite multigraph with numbered vertices and edges is the graph of a list of pairs.** -/
theorem exists_isLink_toGraph_iff {α β : Type*} (G : Graph α β) {n m : ℕ}
    (v : G.vertexSet ≃ Fin n) (f : G.edgeSet ≃ Fin m) :
    ∃ (es : List (Fin n × Fin n)) (h : m = es.length), ∀ e x y,
      (toGraph es).IsLink ((f e).cast h) (v x) (v y) ↔ G.IsLink e x y := by
  have key (i : Fin m) : ∃ p : Fin n × Fin n, ∀ x y,
      s(v x, v y) = s(p.1, p.2) ↔ G.IsLink (f.symm i) x y := by
    obtain ⟨a, b, h⟩ := G.exists_isLink_of_mem_edgeSet (f.symm i).2
    refine ⟨(v ⟨a, h.left_mem⟩, v ⟨b, h.right_mem⟩), fun x y => ?_⟩
    rw [h.isLink_iff_sym2_eq, eq_comm]
    exact ((Sym2.map.injective v.injective).eq_iff (a := s(⟨a, h.left_mem⟩, ⟨b, h.right_mem⟩))
      (b := s(x, y))).trans (Sym2.map.injective Subtype.val_injective).eq_iff.symm
  choose p hp using key
  refine ⟨List.ofFn p, List.length_ofFn.symm, fun e x y => ?_⟩
  have h := hp (f e) x y
  rw [f.symm_apply_apply] at h
  simpa [toGraph] using h

end Graph.Code
