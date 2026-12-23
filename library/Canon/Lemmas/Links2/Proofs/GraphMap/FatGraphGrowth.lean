/-
Metrics, irreducible maps, growth and the valences of graphs: the proofs and the official notions.
-/
import Canon.Lemmas.Links2.Graph.Growth
import Canon.Lemmas.Links2.Graph.Irreducible
import Canon.Lemmas.Links2.Proofs.GraphMap.FatGraph
import Canon.Lemmas.Surface.FatGraph.Growth
import Canon.Published2.Graph.AtLeastTrivalent

/-!
# The growth of maps of fat graphs

The proofs on mapping classes measure how much a map of a fat graph to itself stretches the edges,
and ask that it be irreducible and that the graph be normal.  On the graph without the cyclic orders
these are the official notions.

## Main statements

* `Published2.Links.FatGraphMap.isMetric_iff`: the lengths of the darts.
* `Published2.Links.FatGraphMap.growth_graphMap`: the growth.
* `Published2.Links.FatGraphMap.isIrreducible_graphMap_iff`: irreducible maps.
* `Published2.Links.FatGraphMap.isAtLeastTrivalent_iff`: graphs that are at least trivalent.
-/

namespace Published2.Links.FatGraphMap

open Equiv.Perm

variable {G : Surface.FatGraph}

/-- **Metrics agree**: lengths of the darts are lengths in the sense of the proofs exactly when they
form a metric on the graph. -/
theorem isMetric_iff {w : G.Dart → ℝ} : Graph.IsMetric (graph G) w ↔ G.IsLength w :=
  forall_and

/-- **The growth agrees**: the official growth rate of a map of fat graphs, the spectral radius of
its transition matrix, is the growth of the proofs, the infimum of the factors by which the edges
are stretched at most in some metric. -/
theorem growth_graphMap [Fintype (Graph.Edge (graph G))] [DecidableEq (Graph.Edge (graph G))]
    (g : Surface.FatGraph.FatMap G G) : (graphMap g.toWalkMap).growth = g.growth := by
  rw [GraphMap.growth_eq_sInf]
  have key : ∀ r, g.GrowthLE r ↔ ∃ ℓ, Graph.IsMetric (graph G) ℓ ∧
      ∀ e, (((graphMap g.toWalkMap).onEdge e).map ℓ).sum ≤ r * ℓ e := fun r =>
    exists_congr fun w => and_congr isMetric_iff.symm Iff.rfl
  simp only [← key]
  rcases isEmpty_or_nonempty G.Dart with h | ⟨⟨d⟩⟩
  · have hr : ∀ r, g.GrowthLE r := fun r => ⟨fun _ => 1, ⟨h.elim, h.elim⟩, h.elim⟩
    simp only [hr, and_true, Surface.FatGraph.FatMap.growth, Set.ofPred_true, Real.sInf_univ]
    exact csInf_Ici
  · refine congrArg sInf (Set.ext fun r => ⟨And.right, fun hr => ⟨?_, hr⟩⟩)
    obtain ⟨w, ⟨hw, -⟩, h⟩ := hr
    refine nonneg_of_mul_nonneg_left ((List.sum_nonneg ?_).trans (h d)) (hw d)
    intro x hx
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact (hw e).le

/-- **Irreducible maps agree**: the transition matrix of a map of fat graphs is irreducible exactly
when the map is irreducible in the sense of the proofs. -/
theorem isIrreducible_graphMap_iff (g : Surface.FatGraph.FatMap G G) :
    (graphMap g.toWalkMap).IsIrreducible ↔ g.IsIrreducible :=
  GraphMap.isIrreducible_iff _ g.word_ne_nil

/-- The vertices that are marked in a fat graph of the proofs. -/
def markedVertices (G : Surface.FatGraph) : Set (Quotient (SameCycle.setoid G.σ)) :=
  Quotient.mk _ '' G.marked

/-- A dart is marked exactly when its vertex is. -/
theorem mk_mem_markedVertices {d : G.Dart} :
    (Quotient.mk (SameCycle.setoid G.σ) d) ∈ markedVertices G ↔ d ∈ G.marked := by
  refine ⟨?_, Set.mem_image_of_mem _⟩
  rintro ⟨e, he, h⟩
  obtain ⟨n, rfl⟩ : SameCycle G.σ e d := Quotient.exact h
  clear h
  induction n generalizing e with
  | zero => exact he
  | succ n ih =>
    rw [zpow_add_one, mul_apply]
    exact ih _ ((G.σ_mem_marked e).2 he)
  | pred n ih =>
    rw [zpow_sub_one, mul_apply]
    refine ih _ ((G.σ_mem_marked _).1 ?_)
    rwa [← mul_apply, mul_inv_cancel, one_apply]

/-- **The bounds on the valence agree**: the graph of a fat graph of the proofs, with its marked
vertices, is at least trivalent exactly when the fat graph is normal in the sense of the proofs. -/
theorem isAtLeastTrivalent_iff :
    Graph.IsAtLeastTrivalent (graph G) (markedVertices G) ↔ G.IsNormal := by
  have key : ∀ d : G.Dart, 3 ≤ {e | (graph G).source e = Quotient.mk _ d}.encard ↔
      G.σ (G.σ d) ≠ d := by
    intro d
    have hs : ∀ e, (graph G).source e = Quotient.mk _ d ↔ SameCycle G.σ e d := fun e => by
      rw [source_graph]
      exact Quotient.eq
    simp only [hs]
    refine ⟨fun h h2 => ?_, fun h2 => ?_⟩
    · have hsub : {e | SameCycle G.σ e d} ⊆ {d, G.σ d} := by
        intro e he
        obtain ⟨n, rfl⟩ : SameCycle G.σ d e := SameCycle.symm he
        have hk : ∀ k : ℤ, ((G.σ * G.σ) ^ k) d = d := fun k =>
          zpow_apply_eq_self_of_apply_eq_self h2 k
        obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
        · exact Or.inl (by rw [zpow_mul, zpow_two, hk])
        · exact Or.inr (by
            rw [add_comm, zpow_add, zpow_one, zpow_mul, zpow_two, mul_apply, hk]
            rfl)
      have h3 := (h.trans (Set.encard_le_encard hsub)).trans (Set.encard_insert_le _ _)
      rw [Set.encard_singleton, one_add_one_eq_two] at h3
      exact absurd h3 (by decide)
    · have h1 : G.σ d ≠ d := fun h1 => h2 (by rw [h1, h1])
      have h3 : ({d, G.σ d, G.σ (G.σ d)} : Set G.Dart).encard = 3 :=
        Set.encard_eq_three.2 ⟨_, _, _, h1.symm, h2.symm, G.σ.injective.ne h1.symm, rfl⟩
      rw [← h3]
      refine Set.encard_le_encard ?_
      rintro e (rfl | rfl | rfl)
      exacts [SameCycle.refl _ _, sameCycle_apply_left.2 (SameCycle.refl _ _),
        sameCycle_apply_left.2 (sameCycle_apply_left.2 (SameCycle.refl _ _))]
  refine ⟨fun h d hd => (key d).1 (h _ (mk_mem_markedVertices.not.2 hd)), fun h x hx => ?_⟩
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective x
  exact (key d).2 (h d (mk_mem_markedVertices.not.1 hx))

end Published2.Links.FatGraphMap
