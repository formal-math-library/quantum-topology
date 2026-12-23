import Canon.Lemmas.Kontsevich.Bracketed.Examples
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkDiagram

/-!
# Vertical strands with other brackets below

Three vertical strands with the framing numbers `0` are presented by the diagrams that move the
brackets, and whose integrals are the associator and its inverse.

## Main results

* `FurtherNotions.BracketedIntegral.presents_moveBrackets`, `presents_rebracket`.
-/

open FiniteTypeFoundations Set TangleB

namespace FurtherNotions.BracketedIntegral

/-- **Vertical strands with the framing numbers `0`** are presented by the diagram. -/
theorem presents_moveBrackets (back : Bool) {L : FramedTangleB 3 0}
    (h0 : ∀ i, L.framingNumber i = 0) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : Fin 3 → ℝ}
    (hp : StrictMono p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w)
    (hL : L.toTangleB = verticalStrands w h hw hh p hp.injective hpw) :
    (moveBrackets back).Presents (Equiv.sumEmpty (Fin 3) (Fin 0)).symm L := by
  have hz : ∀ i, (moveBrackets back).writhe i i = 0 := by cases back <;> decide
  exact presents_of_draws (fun i => by rw [h0, hz, Int.cast_zero]) (.refl _) (fun _ => rfl)
    (hL ▸ draws_moveBrackets back hw hh hp hpw)

/-- Vertical strands are presented by the diagram with `x (x x)` above and `(x x) x` below. -/
theorem presents_rebracket {L : FramedTangleB 3 0} (h0 : ∀ i, L.framingNumber i = 0) {w h : ℝ}
    (hw : 0 < w) (hh : 0 < h) {p : Fin 3 → ℝ} (hp : StrictMono p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w)
    (hL : L.toTangleB = verticalStrands w h hw hh p hp.injective hpw) :
    rebracket.Presents (Equiv.sumEmpty (Fin 3) (Fin 0)).symm L :=
  presents_moveBrackets false h0 hw hh hp hpw hL

end FurtherNotions.BracketedIntegral
