/-
Local walks miss the squares of the other crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWalkLocal
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCycle

/-!
# Local walks and other crossings

A local walk passes no inner point of the crossings it does not name, so its step commutes with
theirs.

* `GlFoam.DrawnDiagram.stepStart_ne_node_of_ne`: the points of a local walk.
-/

namespace GlFoam

namespace DrawnDiagram

variable {D : DrawnDiagram} {ι : Type*} {c : ι → Fin D.numCrossings} {L : List (LocalStep ι)}

/-- A local walk passes no inner point of another crossing. -/
theorem stepStart_ne_node_of_ne {u : D.Piece × Bool} (hu : u ∈ D.localWalk c L)
    {d : Fin D.numCrossings} (hd : ∀ i, c i ≠ d) {j : Fin 8} (hj : 4 ≤ j) :
    D.stepStart u ≠ D.node d j := by
  have ne : ∀ i k, D.node (c i) k ≠ D.node d j := by
    intro i k e
    have hend : ∀ e', D.node d j ≠ D.tail e' ∧ D.node d j ≠ D.head e' := D.inner_ne_end d hj
    obtain rfl | rfl | rfl | rfl | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
    exacts [(hend _).1 e.symm, (hend _).1 e.symm, (hend _).2 e.symm, (hend _).2 e.symm,
      hd i (D.inner_inj h e).1]
  obtain ⟨s, -, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨x, b⟩ := u
  obtain ⟨-, rfl | hx⟩ := mem_localBlock.1 hu
  · cases b <;> exact ne _ _
  · obtain ⟨e, rfl, -⟩ := plain_of_mem_localRun hx
    cases b
    exacts [(D.inner_ne_end d hj e).2.symm, (D.inner_ne_end d hj e).1.symm]

end DrawnDiagram

end GlFoam
