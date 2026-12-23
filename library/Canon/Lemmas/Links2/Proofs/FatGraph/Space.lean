/-
The space of a fat graph and the official geometric realization of its graph.
-/
import Canon.Lemmas.Links2.Graph.Realization
import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.Space

/-!
# The space of a fat graph

The proofs on mapping classes glue the space of a fat graph from one interval for every dart, at
whose ends the cycles of the rotation are identified.  It is the official geometric realization of
the graph, which has a point for every vertex as well.

## Main results

* `Published2.Links.FatGraph.spaceHomeomorph`
-/

open Equiv.Perm unitInterval

noncomputable section

namespace Published2.Links.FatGraph

open FatGraphMap (graph source_graph)

variable (G : Surface.FatGraph)

/-- The darts at one vertex start at the same point of the space. -/
theorem mk_zero_eq_of_sameCycle {a b : G.Dart} (h : SameCycle G.σ a b) :
    Surface.FatGraph.Space.mk a 0 = Surface.FatGraph.Space.mk b 0 := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, mul_apply, ← ih]
    exact Quot.sound (.vertex a)
  | pred n ih =>
    rw [zpow_sub_one, mul_apply, ← ih]
    have h := Quot.sound (r := G.Glue) (.vertex (G.σ⁻¹ a))
    rw [← mul_apply, mul_inv_cancel, one_apply] at h
    exact h.symm

/-- **The spaces agree**: the space of a fat graph of the proofs is the official geometric
realization of its graph, and the point at the time `t` of a dart is the same in both. -/
def spaceHomeomorph : G.Space ≃ₜ Graph.Realization (graph G) where
  toFun := Quot.lift (fun p => Graph.Realization.edgePoint (graph G) p.1 p.2) <| by
    rintro _ _ (⟨d, t⟩ | ⟨d⟩)
    · exact (Graph.Realization.edgePoint_reverse d t).symm
    · show Graph.Realization.edgePoint _ d 0 = Graph.Realization.edgePoint _ (G.σ d) 0
      rw [Graph.Realization.edgePoint_zero, Graph.Realization.edgePoint_zero, source_graph,
        source_graph]
      exact congrArg _ (Quotient.sound (sameCycle_apply_right.2 (.refl _ _)))
  invFun := Graph.Realization.lift
    (Quotient.lift (fun d => Surface.FatGraph.Space.mk d 0) fun _ _ => mk_zero_eq_of_sameCycle G)
    Surface.FatGraph.Space.mk (fun d => by rw [source_graph]; rfl)
    (fun d t => (Quot.sound (.rev d t)).symm)
    fun d => continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  left_inv x := by
    obtain ⟨⟨d, t⟩, rfl⟩ := Quot.exists_rep x
    rfl
  right_inv x := by
    rcases Graph.Realization.exists_eq x with ⟨v, rfl⟩ | ⟨d, t, rfl⟩
    · obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
      exact (Graph.Realization.edgePoint_zero d).trans (congrArg _ (source_graph d))
    · rfl
  continuous_toFun := continuous_quot_lift _
    (continuous_prod_of_discrete_left.2 Graph.Realization.continuous_edgePoint)
  continuous_invFun := ContinuousMap.continuous _

/-- The points of the darts agree. -/
theorem spaceHomeomorph_mk (d : G.Dart) (t : I) :
    spaceHomeomorph G (Surface.FatGraph.Space.mk d t) =
      Graph.Realization.edgePoint (graph G) d t :=
  rfl

end Published2.Links.FatGraph
