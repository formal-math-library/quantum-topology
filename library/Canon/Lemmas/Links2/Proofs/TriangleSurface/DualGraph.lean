/-
Triangles that share an edge and the dual graph of their complex.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Lemmas.Links2.Pseudomanifold.DualGraph

/-!
# The dual graph of a set of triangles

Two triangles of a set are adjacent, in the sense of the proofs, when they share an edge with a
given property.  For different triangles this says that they are neighbours in the dual graph of the
complex that the triangles generate, and that their common edge has the property.  So a set of
triangles is connected exactly when its complex is strongly connected.

## Main results

* `Published2.Links.TriangleSurface.adj_iff`
* `Published2.Links.TriangleSurface.isConnected_iff`
-/

open Finset Published2.Pseudomanifold Published2.PureComplex

namespace Published2.Links.TriangleSurface

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

omit [DecidableEq α] in
/-- The facets of the complex of a set of triangles are the triangles. -/
theorem mem_facets_complex (hT : ∀ t ∈ T, t.card = 3) {s : Finset α} :
    s ∈ facets (complex T) 2 ↔ s ∈ T :=
  ⟨fun h => (mem_complex_iff_mem hT three_ne_zero h.2).1 h.1,
    fun h => ⟨(mem_complex_iff_mem hT three_ne_zero (hT s h)).2 h, hT s h⟩⟩

/-- Two different triangles share an edge with the property `P` exactly when they are neighbours in
the dual graph and their intersection has the property `P`. -/
theorem adj_iff (hT : ∀ t ∈ T, t.card = 3) (P : Finset α → Prop) {s t : facets (complex T) 2}
    (hst : s ≠ t) :
    Canon.TriangleSurface.Adj T P s t ↔
      (dualGraph (complex T) 2).Adj s t ∧ P ((s : Finset α) ∩ t) := by
  rw [dualGraph_adj_iff]
  constructor
  · rintro ⟨-, -, e, he, hP, hes, het⟩
    have he₂ := (Canon.TriangleSurface.mem_edges.1 he).1
    rw [inter_eq_of_card s.2.2 t.2.2 (fun h => hst (Subtype.ext h)) he₂ hes het]
    exact ⟨he₂, hP⟩
  · rintro ⟨he₂, hP⟩
    have hs := (mem_facets_complex hT).1 s.2
    exact ⟨hs, (mem_facets_complex hT).1 t.2, _, Canon.TriangleSurface.mem_edges.2
      ⟨he₂, s, hs, inter_subset_left⟩, hP, inter_subset_left, inter_subset_right⟩

/-- Two triangles are joined by triangles that share edges exactly when they are joined by a path
in the dual graph. -/
theorem reflTransGen_iff_reachable (hT : ∀ t ∈ T, t.card = 3) (s t : facets (complex T) 2) :
    Relation.ReflTransGen (Canon.TriangleSurface.Adj T fun _ => True) s t ↔
      (dualGraph (complex T) 2).Reachable s t := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  refine ⟨fun h => ?_, fun h => h.lift _ fun x y hxy => ((adj_iff hT _ hxy.1).2 ⟨hxy, trivial⟩)⟩
  obtain ⟨t, ht⟩ := t
  change Relation.ReflTransGen _ _ t at h
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    have hx := (mem_facets_complex hT).2 hxy.1
    by_cases h : x = y
    · exact h ▸ ih hx
    · exact (ih hx).tail ((adj_iff hT (s := ⟨x, hx⟩) (t := ⟨y, ht⟩) _
        fun h' => h (congrArg Subtype.val h')).1 hxy).1

/-- A set of triangles is connected in the sense of the proofs exactly when its complex is strongly
connected. -/
theorem isConnected_iff (hT : ∀ t ∈ T, t.card = 3) :
    Canon.TriangleSurface.IsConnected T ↔ IsStronglyConnected (complex T) 2 := by
  have hmem {s} := mem_facets_complex hT (s := s)
  rw [IsStronglyConnected, SimpleGraph.connected_iff, and_comm, Canon.TriangleSurface.IsConnected]
  refine and_congr ⟨fun ⟨t, ht⟩ => ⟨t, hmem.2 ht⟩, fun ⟨t⟩ => ⟨t, hmem.1 t.2⟩⟩
    ⟨fun h s t => ?_, fun h s hs t ht => ?_⟩
  · exact (reflTransGen_iff_reachable hT s t).1 (h s (hmem.1 s.2) t (hmem.1 t.2))
  · exact (reflTransGen_iff_reachable hT ⟨s, hmem.2 hs⟩ ⟨t, hmem.2 ht⟩).2 (h _ _)

end Published2.Links.TriangleSurface
