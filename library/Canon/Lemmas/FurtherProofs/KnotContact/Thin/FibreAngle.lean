/-
The third coordinate of discs in the quadric along the torus of a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SpinorFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# Fibre angles

A disc in the quadric carries frames that are given by its points.  On the torus over a thin knot
their third coordinate is a function of the two others.  Once about the knot it comes back; once
along the knot it grows by whole turns, whose number depends on the braid.  So the number of fibre
spheres of a disc can be read off its two other coordinates, up to numbers of its chords.

## Main definitions

* `KnotContact.LinkCoordinates.IsFibreAngle S κ γ`: `γ` is this function, and it grows by `κ` turns.
* `KnotContact.LinkCoordinates.FramedChord.turn`: the number of a framed chord.
-/

noncomputable section

namespace KnotContact.LinkCoordinates

variable {K : SpaceKnot} {p : Space} (S : LinkCoordinates K p)

/-- On the torus over the knot the frames of the points of the quadric have the third coordinate `γ`,
which grows by `κ` whole turns once along the knot. -/
structure IsFibreAngle (κ : ℤ) (γ : ℝ × ℝ → ℝ) : Prop where
  continuous : Continuous γ
  add_left : ∀ a, γ (a.1 + 2 * Real.pi, a.2) = γ a + 2 * Real.pi * κ
  add_right : ∀ a, γ (a.1, a.2 + 2 * Real.pi) = γ a
  hasCoordinates : ∀ (a : ℝ × ℝ) (w : Fin 3 → ℂ), w = quadricPoint (torusPoint K S.normal a.1 a.2) →
    w 0 + Complex.I * w 1 ≠ 0 ∧ w 2 ≠ 1 ∧ S.HasCoordinates (torusPoint K S.normal a.1 a.2)
      (spinorFrame ((w 0 + Complex.I * w 1) / (1 - w 2)) 1) ![a.1, a.2, γ a]

variable {S}

/-- By how much the third coordinate grows along a framed chord, compared with `γ`. -/
def FramedChord.turn (e : S.FramedChord) (γ : ℝ × ℝ → ℝ) : ℝ :=
  e.left 2 - γ (e.left 0, e.left 1) - (e.right 2 - γ (e.right 0, e.right 1))

end KnotContact.LinkCoordinates

end
