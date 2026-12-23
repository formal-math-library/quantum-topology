/-
Cliques and convex sets of the graphs of fine patterns.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Trace
import Canon.Published2.GraphConvexity
import Canon.Published3.SimplicialComplex.FlagComplex

/-!
# Cliques and convex sets of graphs

The proofs subdivide the complex of the cliques with at most three vertices of a graph, and they
call a set of vertices convex when it contains the middle of every path of two edges between two of
its members that are not adjacent.  The first is the part of dimension at most two of the flag complex,
the second is local convexity.

## Main results

* `Published2.Links.FinePattern.mem_cliques_iff`: the cliques.
* `Published2.Links.FinePattern.isConvexSet_iff`: the convex sets.
-/

namespace Published2.Links.FinePattern

/-- The nonempty members of `FinePattern.cliques G` are the simplices of the flag complex of `G` of
dimension at most two, for every graph `G`.  The empty set, which is no simplex, is also a member
of `FinePattern.cliques G`. -/
theorem mem_cliques_iff {V : Type*} {G : SimpleGraph V} {s : Finset V} :
    s ∈ _root_.FinePattern.cliques G ↔ s = ∅ ∨ s.card ≤ 3 ∧ s ∈ Published3.SimplicialComplex.flagComplex G := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [_root_.FinePattern.cliques]
  · exact (or_iff_right hs.ne_empty).trans (and_congr_right fun _ => and_iff_right hs) |>.symm

/-- A set of vertices of a graph is convex in the sense of `FinePattern.IsConvexSet` exactly when it
is locally convex, for every graph and every set of vertices. -/
theorem isConvexSet_iff {W : Type*} (G : SimpleGraph W) (S : Set W) :
    _root_.FinePattern.IsConvexSet G S ↔ GraphConvexity.IsLocallyConvex G S := by
  refine ⟨fun h x hx y hy hxy q hq => ?_, fun h x y q hx hy hne hn hxq hyq => ?_⟩
  · obtain ⟨hne, hn, -⟩ := SimpleGraph.edist_eq_two_iff.1 hxy
    exact h hx hy hne hn hq.1 hq.2
  · exact h x hx y hy (SimpleGraph.edist_eq_two_iff.2 ⟨hne, hn, q, hxq, hyq⟩) ⟨hxq, hyq⟩

end Published2.Links.FinePattern
