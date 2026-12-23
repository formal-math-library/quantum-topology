import Canon.Lemmas.FloerAnalysis.GLUB.GluedChart
import Canon.Published2.Pregluing

/-!
# Gluing in time

The proofs on glued strips glue two functions of a point of the strip and of a further variable: the
first one, moved back by `T`, up to the time zero, and then the second one, moved on by `T`.  This
is the official splice, for the shifts `-T` and `T`.
-/

namespace Published2.Links.FloerAnalysis

open _root_.FloerAnalysis.GLUB (glueTime)

/-- For every `T`, every two functions and every value `z` of the further variable, the glued
function on the strip is the official splice of the two functions on the strip. -/
theorem glueTime_eq_splice {Z Y : Type*} (T : ℝ) (f₁ f₂ : (ℝ × ℝ) × Z → Y) (z : Z) :
    (fun p => glueTime T f₁ f₂ (p, z)) =
      Pregluing.splice (-T) T (fun p => f₁ (p, z)) fun p => f₂ (p, z) := by
  funext p
  simp [glueTime, Pregluing.splice, sub_eq_add_neg, Prod.add_def]

end Published2.Links.FloerAnalysis
