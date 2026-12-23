import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.Graph.PlanarEdgeList

/-!
# Planar instances and planar edge lists

`Graph.IsPlanarInstance` reads a multigraph from a list of unordered pairs by writing the ends
of every pair in increasing order.  The order of the two ends of an edge does not matter for
planarity (`Graph.IsPlanar.toGraph_of_map_eq`), so a list of ordered pairs gives a planar
instance exactly when its own multigraph is planar (`Graph.isPlanarInstance_mk_map_iff`), and a
multigraph with classes is a planar instance exactly when the multigraph of its list of edges
is planar (`Graph.Classed.isPlanarInstance_toSym_iff`).
-/

namespace Graph

/-- The list of unordered pairs of a list of ordered pairs is a planar instance exactly when the
multigraph of the list of ordered pairs is planar. -/
theorem isPlanarInstance_mk_map_iff {n : ℕ} (es : List (Fin n × Fin n)) :
    IsPlanarInstance ⟨n, es.map fun p => s(p.1, p.2)⟩ ↔ (Code.toGraph es).IsPlanar := by
  have heq : ((es.map fun p => s(p.1, p.2)).map fun e => (e.inf, e.sup)).map
      (fun p => s(p.1, p.2)) = es.map fun p => s(p.1, p.2) := by
    rw [List.map_map]
    have hid : ∀ l : List (Sym2 (Fin n)),
        l.map ((fun p : Fin n × Fin n => s(p.1, p.2)) ∘ fun e => (e.inf, e.sup)) = l := by
      intro l
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun e _ => Sym2.sortEquiv.left_inv e
    exact hid _
  exact ⟨IsPlanar.toGraph_of_map_eq heq, IsPlanar.toGraph_of_map_eq heq.symm⟩

/-- A multigraph with classes is a planar instance exactly when the multigraph of its list of
edges is planar. -/
theorem Classed.isPlanarInstance_toSym_iff {r : ℕ} (G : Classed r) :
    IsPlanarInstance G.toSym ↔ (Code.toGraph G.edges).IsPlanar := by
  have h : G.toSym = ⟨G.1, G.edges.map fun p => s(p.1, p.2)⟩ := by
    unfold Classed.toSym Classed.edges
    rw [List.map_map]
    rfl
  rw [h]
  exact isPlanarInstance_mk_map_iff G.edges

end Graph
