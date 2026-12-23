/-
Diagrams with all legs on one moving line.
-/
import Canon.Lemmas.Jacobi.Strands.Holonomy

/-!
# All legs on one line

A diagram whose legs lie on one line only moves by a translation, so its weight vanishes.

## Main results

* `Jacobi.Strands.pieceDensity_eq_zero_of_oneLine`
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} (p v : Feet n) {col : Fin s → Fin n} (root : Fin s)
  (D : Diagram (Fin t) (Fin s))

theorem det_matrix_oneLine {c : Fin n} (hc : ∀ l, col l = c) (u : Coord t s) :
    ((system p v col root D).matrix u).det = 0 := by
  set z : Coord t s :=
    Sum.elim (fun a => ![v c 0, v c 1, 0] a.2) (Pi.single root 1) with hz
  have key : ∀ a i, (pointMap p v col root a i).linear z = ![v c 0, v c 1, 0] i := by
    rintro (a | l) i
    · simp [pointMap, coordinate, hz]
    · rcases eq_or_ne l root with rfl | hl <;>
        fin_cases i <;> simp [pointMap, coordinate, height, *]
  refine Matrix.exists_mulVec_eq_zero_iff.1
    ⟨z, fun h0 => by simpa [hz] using congrFun h0 (Sum.inr root), funext fun i => ?_⟩
  rw [SlopeSystem.matrix_mulVec]
  simp [system, edgeMap, key]

/-- **A piece with all legs on one line has weight zero.** -/
theorem pieceDensity_eq_zero_of_oneLine (P : Piece n) {c : Fin n} (hc : ∀ l, P.col l = c) :
    pieceDensity p v P = 0 :=
  funext fun u => indicator_of_notMem
    (fun h : u ∈ admissibleSlopes p v P.col 0 P.graph univ =>
      h.1 (det_matrix_oneLine p v 0 P.graph hc u)) _

end Jacobi.Strands

end
