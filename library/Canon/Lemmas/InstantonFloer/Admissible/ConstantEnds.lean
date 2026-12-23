/-
Paths that are constant at both ends.
-/
import Mathlib.Data.Real.Basic

/-!
# Paths that are constant at both ends

The relative grading of the instanton homology is the index along a path of connections that is
constant before the time `0` and after the time `1`.

## Main definition

* `InstantonFloer.Admissible.IsConstantAtEnds`
-/

namespace InstantonFloer.Admissible

/-- The path `B` is `u` at all negative times and `v` at all times after `1`. -/
def IsConstantAtEnds {α : Type*} (B : ℝ → α) (u v : α) : Prop :=
  (∀ t ≤ 0, B t = u) ∧ ∀ t, 1 ≤ t → B t = v

end InstantonFloer.Admissible
