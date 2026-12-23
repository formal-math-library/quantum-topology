/-
The switch of the official operators is constant early and late.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedTerms

/-!
# The switch along the line

## Main results

* `FurtherProofs.InstantonKnot.isSwitch_switchTime`: the switch is constant early and late.
-/

open Manifold Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The switch is constant early and late. -/
theorem isSwitch_switchTime : IsSwitch switchTime where
  contDiff := Real.smoothTransition.contDiff.comp contDiff_neg
  exists_eq := ⟨1, fun t ht => Real.smoothTransition.one_of_one_le (le_neg.1 ht),
    fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)⟩

end FurtherProofs.InstantonKnot
