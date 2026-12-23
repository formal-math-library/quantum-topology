/-
Coordinates of the ends of chords along a thin knot that is cut at one place.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FibreAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Naming

/-!
# Coordinates along a cut knot

The coordinates of the ends of a chord are unique up to whole turns.  If the knot is cut at one
place, they can be chosen along the rest of it, with covectors between two directions.  Then an arc
has a class only if it passes the cut or if the covector makes half a turn.

## Main definitions

* `KnotContact.Thin.IsCutFraming`: framed chords with such coordinates.
* `KnotContact.Thin.SlicedChord.firstEnds`: the ends of a chord on the strand that is cut.
-/

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ} {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- The ends of the framed chords `F` have coordinates along the knot cut at the angle `θ₀`.  The
covectors have angles `Θ` between `-π` and `π` at short chords, near `0` and `π` at long ones, and
the fibre angle `γ` does not turn between the ends of a chord. -/
structure IsCutFraming (θ₀ : ℝ) (Θ : (Fin 3 → ℝ) → ℝ) (γ : ℝ × ℝ → ℝ)
    (F : SlicedChord n m → S.FramedChord) : Prop where
  left_mem : ∀ x, n * (F x).left 0 ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi * n)
  right_mem : ∀ x, n * (F x).right 0 ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi * n)
  short : ∀ x, ¬ x.IsLong → |Θ (F x).left| ≤ Real.pi ∧ Θ (F x).right = Θ (F x).left
  long : ∀ x, x.IsLong → |Θ (F x).left| < 1 / 2 ∧ |Θ (F x).right - Real.pi| < 1 / 2
  turn_eq_zero : ∀ x, (F x).turn γ = 0

/-- How many ends the chord has on the strand `0` at the narrow slice `s`: where it ends minus where
it begins. -/
def SlicedChord.firstEnds (s : ZMod (2 * m)) : SlicedChord n m → ℤ
  | a t p => if t = s then (if p.1.1.val = 0 then 1 else 0) - if p.1.2.val = 0 then 1 else 0 else 0
  | c t i j => (if opposite t = s ∧ i.val = 0 then 1 else 0) - if t = s ∧ j.val = 0 then 1 else 0
  | _ => 0

end KnotContact.Thin

end
