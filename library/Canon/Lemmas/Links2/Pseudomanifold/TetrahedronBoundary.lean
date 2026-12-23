import Canon.Lemmas.Links2.Pseudomanifold.DualGraph
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# The boundary of a tetrahedron is strongly connected
-/

namespace Published2.Pseudomanifold

open Geometry

/-- The boundary of a tetrahedron is strongly connected: any two of its triangles share an edge. -/
theorem isStronglyConnected_stdSimplexBoundary : Pseudomanifold.IsStronglyConnected
    (SimplicialComplex.stdSimplexBoundary 3).toPreAbstractSimplicialComplex 2 := by
  classical
  have hinj : Function.Injective fun i : Fin 4 => Finsupp.single i (1 : ℝ) :=
    Finsupp.single_left_injective one_ne_zero
  have hcard : ∀ u w : Finset (Fin 4), u.card = 3 → w.card = 3 → u ≠ w → (u ∩ w).card = 2 := by
    decide
  refine { preconnected := ?_, nonempty := ⟨_, ⟨{0, 1, 2}, by decide, rfl⟩, ?_⟩ }
  · rintro ⟨_, ⟨u, hu, rfl⟩, hu'⟩ ⟨_, ⟨w, hw, rfl⟩, hw'⟩
    rw [Finset.card_image_of_injective _ hinj] at hu' hw'
    by_cases h : u = w
    · subst h
      exact .rfl
    · refine SimpleGraph.Adj.reachable ((dualGraph_adj_iff _ _).2 ?_)
      rw [← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj]
      exact hcard u w hu' hw' h
  · exact Finset.card_image_of_injective _ hinj

end Published2.Pseudomanifold
