/-
The odd vertices of the second graph of the extended Haagerup pair.
-/
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.GraphRigid
import Canon.Published2.PointedGraph.Depth

/-!
# The odd vertices of the second extended Haagerup graph

`SmallIndexSubfactors.ExtendedHaagerup.DualOddVertex` lists the vertices at odd distance from the
base vertex of the second graph of the extended Haagerup pair.  They are the odd vertices
`Published2.PointedGraph.oddVertices` of that graph.

## Main results

* `Published2.Links.OddVertices.range_dualOddVertex`
-/

namespace Published2.Links.OddVertices

open SmallIndexSubfactors.ExtendedHaagerup

/-- In a graph whose edges join a set of vertices to its complement, a walk that starts outside
the set ends in it exactly when its length is odd. -/
theorem odd_length_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : ∀ v w, G.Adj v w → (v ∈ S ↔ w ∉ S)) {a b : V} (p : G.Walk a b) :
    Odd p.length ↔ (a ∈ S ↔ b ∉ S) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one, ih, hS _ _ h]
    tauto

/-- The vertices of the second extended Haagerup graph are joined to the base vertex. -/
theorem reachable (v : Fin 12) : (SimpleGraph.fromRel fun v w =>
    PointedGraph.extendedHaagerupDual.adj v w ≠ 0).Reachable
      PointedGraph.extendedHaagerupDual.base v := by
  have h : ∀ v : Fin 12, v ≠ 0 → ∃ w < v, PointedGraph.extendedHaagerupDual.adj w v ≠ 0 := by
    decide
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases eq_or_ne v 0 with rfl | hv
    · exact .refl _
    · obtain ⟨w, hw, hwv⟩ := h v hv
      exact (ih w hw).trans ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hw.ne, .inl hwv⟩).reachable

/-- **The odd vertices.**  The vertices listed in `DualOddVertex` are the odd vertices of the second
graph of the extended Haagerup pair. -/
theorem range_dualOddVertex : Set.range (Subtype.val : DualOddVertex → Fin 12) =
    PointedGraph.oddVertices PointedGraph.extendedHaagerupDual := by
  have hr : Set.range (Subtype.val : DualOddVertex → Fin 12) =
      {v | v ∈ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12))} := Subtype.range_coe
  have hS : ∀ v w, (SimpleGraph.fromRel fun v w =>
      PointedGraph.extendedHaagerupDual.adj v w ≠ 0).Adj v w →
        (v ∈ {v | v ∈ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12))} ↔
          w ∉ {v | v ∈ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12))}) := fun v w h =>
    ((SimpleGraph.fromRel_adj _ _ _).1 h).2.elim (extendedHaagerupDual_bipartite v w)
      fun h => (not_iff_comm.1 (extendedHaagerupDual_bipartite w v h).symm).symm
  have h0 : PointedGraph.extendedHaagerupDual.base ∉
      {v | v ∈ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12))} := by decide
  rw [hr]
  ext v
  obtain ⟨p, hp⟩ := (reachable v).exists_walk_length_eq_edist
  have hv := odd_length_iff hS p
  constructor
  · exact fun h => ⟨p.length, hv.2 (by tauto), hp.symm⟩
  · rintro ⟨n, hn, hvn⟩
    obtain rfl : p.length = n := Nat.cast_injective (hp.trans hvn)
    have := hv.1 hn
    tauto

end Published2.Links.OddVertices
