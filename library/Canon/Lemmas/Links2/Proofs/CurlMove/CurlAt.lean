import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlCode
import Canon.Published2.CurlMove

/-!
# The code with a negative curl

The proofs put a negative curl into a strand of a diagram code.  The official notion puts a curl of
either sign there.  The negative curls are the same: only the ends at the new crossing are numbered
from the next one on, and the arc that gets the curl is named by its other end.

## Main results

* `edge_curlAt`, `isOver_curlAt`: the arcs and the strands passing over agree when the ends at the
  new crossing are renumbered.
* `add_iso_curlAt`: the two codes are codes of the same diagram.
-/

open Diagram Published2.CurlMove

namespace Published2.Links.CurlMove

/-- The darts of a code with a new crossing, with the numbers of the ends there raised by one. -/
def turn {n : ℕ} (d : Fin (n + 1) × ZMod 4) : Fin (n + 1) × ZMod 4 :=
  (d.1, d.2 + Pi.single (M := fun _ => ZMod 4) (Fin.last n) 1 d.1)

/-- The other darts keep their numbers. -/
theorem turn_liftDart {n : ℕ} (d : Fin n × ZMod 4) : turn (liftDart d) = liftDart d :=
  Prod.ext rfl ((congrArg (d.2 + ·) (Pi.single_eq_of_ne (Fin.castSucc_ne_last d.1) _)).trans
    (add_zero _))

/-- The numbers at the new crossing are raised. -/
theorem turn_last {n : ℕ} (i : ZMod 4) : turn (Fin.last n, i) = (Fin.last n, i + 1) :=
  Prod.ext rfl (congrArg (i + ·) (Pi.single_eq_same _ _))

variable (P : PD) (t : P.Dart ⊕ Fin P.loops)

/-- The arcs of the code with a negative curl are those of the official one. -/
theorem edge_curlAt (d : Fin (P.numCrossings + 1) × ZMod 4) :
    (P.curlAt t).edge (turn d) = turn ((add P (t.map P.edge id) false).edge d) := by
  cases t with
  | inl b =>
    change curlEdge P.edge (some b) (turn d) = turn (arcs P.edge (P.edge b) d)
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [turn_liftDart, arcs_liftDart, P.edge_edge]
      split_ifs with h₁ h₂
      · rw [h₁, curlEdge_some_edge P.edge_edge P.edge_ne, turn_last]
        rfl
      · rw [h₂, curlEdge_some_self P.edge_ne, turn_last]
        rfl
      · rw [curlEdge_some_of_ne P.edge_edge b h₂ h₁, turn_liftDart]
    · rw [turn_last, arcs_last, P.edge_edge]
      have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases hi i with rfl | rfl | rfl | rfl
      · exact (curlEdge_last_one _).trans (turn_last 1).symm
      · exact (curlEdge_last_two _).trans (turn_last 0).symm
      · exact (curlEdge_some_last_three P.edge_ne b).trans (turn_liftDart _).symm
      · exact (curlEdge_some_last_zero b).trans (turn_liftDart b).symm
  | inr l =>
    change curlEdge P.edge none (turn d) = turn (arcsBeside P.edge d)
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [turn_liftDart, arcsBeside_liftDart, turn_liftDart, curlEdge_none_liftDart]
    · rw [turn_last, arcsBeside_last, turn_last, curlEdge_none_last]
      exact congrArg _ ((by decide : ∀ i : ZMod 4,
        3 - (i + 1) = (if i = 0 ∨ i = 2 then i + 1 else i - 1) + 1) i)

/-- The strands passing over are those of the official code. -/
theorem isOver_curlAt (d : Fin (P.numCrossings + 1) × ZMod 4) :
    (P.curlAt t).isOver (turn d) = (add P (t.map P.edge id) false).isOver d := by
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [turn_liftDart, PD.curlAt_isOver_liftDart]
    unfold add liftDart
    simp only [Fin.lastCases_castSucc]
  · rw [turn_last, PD.curlAt_isOver_last]
    unfold add
    simp only [Fin.lastCases_last]
    revert i
    decide

/-- **The code with a negative curl is the official one.** Putting a negative curl on the arc at a
dart, or on a component without crossings, gives the diagram of the official notion, for the other
end of the arc or the same component. The crossings are numbered alike. -/
theorem add_iso_curlAt : (add P (t.map P.edge id) false).Iso (P.curlAt t) :=
  ⟨by cases t <;> rfl, Equiv.refl _, Pi.single (Fin.last _) 1, fun c i => edge_curlAt P t (c, i),
    fun c i => isOver_curlAt P t (c, i)⟩

end Published2.Links.CurlMove
