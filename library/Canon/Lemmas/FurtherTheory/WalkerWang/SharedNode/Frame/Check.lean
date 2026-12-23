/-
The check of the nodes in the frame of the splitting.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Frame.Code

/-!
# All nodes are in the table

The kernel runs the test of the vertices, one for each direction that may be missing.

## Main results

* `FurtherTheory.WalkerWang.Frame.checkVertex_eq_true`: all vertices pass.
-/

namespace FurtherTheory.WalkerWang.Frame

/-- A vertex with all six directions passes. -/
theorem check_full : checkVertex none = true := by
  decide +kernel

/-- A vertex without the least axis forwards passes. -/
theorem check_zero_true : checkVertex (some (0, true)) = true := by
  decide +kernel

/-- A vertex without the least axis backwards passes. -/
theorem check_zero_false : checkVertex (some (0, false)) = true := by
  decide +kernel

/-- A vertex without the middle axis forwards passes. -/
theorem check_one_true : checkVertex (some (1, true)) = true := by
  decide +kernel

/-- A vertex without the middle axis backwards passes. -/
theorem check_one_false : checkVertex (some (1, false)) = true := by
  decide +kernel

/-- A vertex without the greatest axis forwards passes. -/
theorem check_two_true : checkVertex (some (2, true)) = true := by
  decide +kernel

/-- A vertex without the greatest axis backwards passes. -/
theorem check_two_false : checkVertex (some (2, false)) = true := by
  decide +kernel

/-- **All vertices pass.** -/
theorem checkVertex_eq_true : ∀ miss : Option Dir, checkVertex miss = true
  | none => check_full
  | some (0, true) => check_zero_true
  | some (0, false) => check_zero_false
  | some (1, true) => check_one_true
  | some (1, false) => check_one_false
  | some (2, true) => check_two_true
  | some (2, false) => check_two_false

end FurtherTheory.WalkerWang.Frame
