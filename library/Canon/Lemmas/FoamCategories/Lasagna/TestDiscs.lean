/-
Regions of the plane for the tests of moves of drawn diagrams.
-/
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# Regions for the tests of moves

* `FoamCat.MoveMapsSanity.unitDisc`: the round unit disc.
* `FoamCat.MoveMapsSanity.bigDisc`: a round disc round two overlapping circles.
* `FoamCat.MoveMapsSanity.curlBox`: a box round part of two curls.
-/

namespace FoamCat.MoveMapsSanity

/-- The unit disc. -/
def unitDisc : Set (ℝ × ℝ) := roundDisc 0 1

/-- A disc round two overlapping circles. -/
def bigDisc : Set (ℝ × ℝ) := roundDisc (4, 3 / 2) 6

/-- A box that contains the crossing and one loop of the left curl and a piece of the next one. -/
def curlBox : Set (ℝ × ℝ) := {x | (0 ≤ x.1 ∧ x.1 ≤ 6) ∧ 0 ≤ x.2 ∧ x.2 ≤ 2}

end FoamCat.MoveMapsSanity
