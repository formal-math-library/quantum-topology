/-
The braids and strands of the two sporadic families on a common scale.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Routes
import Mathlib.Tactic.NormNum

/-!
# The two models

The braid of type IX turns four times along the core with slope just below `7 / 5`, that of type X
six times with slope just below `5 / 8`; both are torus knots of type `(2, 11)`.  The line meets
the braid once, after two turns, and follows one strand in type IX and two in type X.

## Main results

* `FloerLinks.Greene.Sporadic.modelIX`, `modelX`: the two models.
-/

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-- The braid and the line of type IX, in units of `1 / 5000` of a turn. -/
def modelIX : Model where
  size := 5000
  foot := 2600
  foot_pos := by norm_num
  foot_lt := by norm_num
  turns := 4
  lift := 7
  period := 5
  step := 6900
  line := [⟨13800, 18800, 25⟩]
  turns_pos := by norm_num
  period_pos := by norm_num
  slope_eq := by norm_num [braidSlope]
  end_eq := by norm_num [endPlace, braidSlope, Int.fract, Int.floor_eq_iff]

/-- The braid and the line of type X, in units of `1 / 1120` of a turn. -/
def modelX : Model where
  size := 1120
  foot := 780
  foot_pos := by norm_num
  foot_lt := by norm_num
  turns := 6
  lift := 5
  period := 8
  step := 690
  line := [⟨1380, 1960, 5⟩, ⟨1960, 2500, 5⟩]
  turns_pos := by norm_num
  period_pos := by norm_num
  slope_eq := by norm_num [braidSlope]
  end_eq := by norm_num [endPlace, braidSlope, Int.fract, Int.floor_eq_iff]

end FloerLinks.Greene.Sporadic

end
