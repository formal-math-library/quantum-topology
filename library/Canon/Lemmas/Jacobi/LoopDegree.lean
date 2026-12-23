/-
The loop degree of Jacobi diagrams under renaming and under the relations AS and IHX.
-/
import Canon.Lemmas.Jacobi.KeepPlain

/-!
# The loop degree under the relations of open diagrams

A connected uni-trivalent graph with `a` trivalent vertices and `b` legs has first Betti number
`(a - b) / 2 + 1`.  Connectedness and the numbers of vertices and legs are kept by renaming, by
reversing the cyclic order at a vertex and by the moves of IHX.

## Main definitions

* `Jacobi.TangleDiagram.HasLoopDegree D n`: the graph of `D` is connected and has first Betti
  number `n`.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The graph of `D` is connected and has first Betti number `n`. -/
def HasLoopDegree (D : TangleDiagram S) (n : ℕ) : Prop :=
  D.graph.Connected ∧ Fintype.card D.V + 2 = Fintype.card D.L + 2 * n

theorem connected_graph_iff {D E : TangleDiagram S} {κ : S → SiteKind} (h : Iso κ D E) :
    E.graph.Connected ↔ D.graph.Connected := by
  obtain ⟨f, g, hg, -⟩ := h
  refine and_congr (Equiv.sumCongr f g).nonempty_congr.symm ?_
  refine ⟨fun h a b => ?_, fun h a b => ?_⟩
  · have h' := h (Sum.map f g a) (Sum.map f g b)
    rw [hg] at h'
    exact (Diagram.linked_map_sumCongr_iff D.graph f g a b).mp h'
  · obtain ⟨a, rfl⟩ := (Equiv.sumCongr f g).surjective a
    obtain ⟨b, rfl⟩ := (Equiv.sumCongr f g).surjective b
    rw [hg]
    exact (Diagram.linked_map_sumCongr_iff D.graph f g a b).mpr (h a b)

/-- Identified diagrams have the same loop degree. -/
theorem hasLoopDegree_iso {D E : TangleDiagram S} {κ : S → SiteKind} (h : Iso κ D E) (n : ℕ) :
    E.HasLoopDegree n ↔ D.HasLoopDegree n := by
  have hc := connected_graph_iff h
  obtain ⟨f, g, -, -⟩ := h
  rw [HasLoopDegree, HasLoopDegree, hc, Fintype.card_congr f, Fintype.card_congr g]

/-- Reversing the cyclic order at a vertex keeps the loop degree. -/
theorem hasLoopDegree_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (n : ℕ) :
    (D.swapSlots v i j).HasLoopDegree n ↔ D.HasLoopDegree n :=
  and_congr (and_congr Iff.rfl (forall₂_congr fun a b => linked_swapSlots_iff D v i j a b))
    Iff.rfl

/-- The other two diagrams of an IHX relation have the loop degree of the first. -/
theorem hasLoopDegree_ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) (n : ℕ) :
    (D.ihxSwap v w j hD hj).HasLoopDegree n ↔ D.HasLoopDegree n :=
  and_congr (and_congr Iff.rfl (forall₂_congr fun a b => linked_ihxSwap_iff D v w j hD hj a b))
    Iff.rfl

end TangleDiagram

end Jacobi
