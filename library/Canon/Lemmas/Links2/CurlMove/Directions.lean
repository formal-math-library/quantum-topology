/-
The directions of the strands of a link diagram code after a curl has been added.
-/
import Canon.Lemmas.Links2.CurlMove.Arcs

/-!
# The directions after a first Reidemeister move

When a curl is added to an oriented diagram, the old strands keep their directions, and the strand
with the curl runs around the loop in one of the two senses.

## Main definition

* `Published2.CurlMove.directions`: the directions at the darts after a curl has been added.

## Main results

* `Published2.CurlMove.directions_opp`: a strand leaves a crossing opposite to where it arrives.
* `Published2.CurlMove.directions_arcs`, `Published2.CurlMove.directions_arcsBeside`: an arc leaves
  one of its ends.
-/

open Diagram

namespace Published2.CurlMove

variable {n : ℕ}

/-- The directions at the darts after a curl has been added, where `out` tells at which old darts
the strand leaves its crossing. At the new crossing it leaves at the darts `0` and `3` if `ccw` is
true, and at the other two if `ccw` is false; the loop, which joins the darts `0` and `1`, is passed
counterclockwise in the first case and clockwise in the second. -/
def directions (out : Fin n × ZMod 4 → Bool) (ccw : Bool) (d : Fin (n + 1) × ZMod 4) : Bool :=
  Fin.lastCases (motive := fun _ => Bool) (decide (d.2 = 0 ∨ d.2 = 3) == ccw)
    (fun c => out (c, d.2)) d.1

variable {out : Fin n × ZMod 4 → Bool} {ccw : Bool}

/-- The old darts keep their directions. -/
theorem directions_liftDart (d : Fin n × ZMod 4) : directions out ccw (liftDart d) = out d :=
  Fin.lastCases_castSucc (motive := fun _ => Bool) d.1

/-- The directions at the new crossing. -/
theorem directions_last (i : ZMod 4) :
    directions out ccw (Fin.last n, i) = (decide (i = 0 ∨ i = 3) == ccw) :=
  Fin.lastCases_last

/-- A strand leaves a crossing opposite to where it arrives. -/
theorem directions_opp (h : ∀ d : Fin n × ZMod 4, out (d.1, d.2 + 2) = !out d)
    (d : Fin (n + 1) × ZMod 4) : directions out ccw (d.1, d.2 + 2) = !directions out ccw d := by
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · exact (directions_liftDart (d.1, d.2 + 2)).trans
      ((h d).trans (congrArg not (directions_liftDart d).symm))
  · refine (directions_last (i + 2)).trans (Eq.trans ?_ (congrArg not (directions_last i).symm))
    revert i ccw
    decide

variable {e : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- An arc leaves one of its ends, if the curl has been added on the arc through a dart at which the
strand leaves exactly if `ccw` is true. -/
theorem directions_arcs (h : ∀ d, out (e d) = !out d) {x : Fin n × ZMod 4} (hx : out x = ccw)
    (d : Fin (n + 1) × ZMod 4) : directions out ccw (arcs e x d) = !directions out ccw d := by
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [arcs_liftDart, directions_liftDart]
    split_ifs with h1 h2
    · rw [directions_last, h1, hx]
      cases ccw <;> rfl
    · rw [directions_last, h2, h, hx]
      cases ccw <;> rfl
    · rw [directions_liftDart, h]
  · rw [arcs_last, directions_last]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl
    · exact (directions_last 1).trans (by cases ccw <;> rfl)
    · exact (directions_last 0).trans (by cases ccw <;> rfl)
    · exact (directions_liftDart x).trans (hx.trans (by cases ccw <;> rfl))
    · exact (directions_liftDart (e x)).trans ((h x).trans (by rw [hx]; cases ccw <;> rfl))

/-- An arc leaves one of its ends, if the curl has been added on a component without crossings. -/
theorem directions_arcsBeside (h : ∀ d, out (e d) = !out d) (d : Fin (n + 1) × ZMod 4) :
    directions out ccw (arcsBeside e d) = !directions out ccw d := by
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [arcsBeside_liftDart, directions_liftDart, directions_liftDart, h]
  · rw [arcsBeside_last, directions_last, directions_last]
    revert i ccw
    decide

end Published2.CurlMove
