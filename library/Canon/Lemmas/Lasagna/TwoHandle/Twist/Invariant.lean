/-
The twist lemma from the cut of the model.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Cut
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.CutEnds
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Finger
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Tube
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Turn

/-!
# The twist lemma

The turn law and the cut law make the turned products act as the identity.

## Main results

* `Lasagna.TwistModel.twistInvariant_of_modelCut`: for a theory that cuts necks, from the cut of
  the model.
-/

open scoped Manifold
open Metric

noncomputable section

namespace Lasagna.TwistModel

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {A : Theory.{v} R N}

/-- **The twist lemma.** -/
theorem twistInvariant_of_modelCut (hA : A.IsNeckCutting) (hcut : ModelCut A) :
    TwistInvariant A T :=
  twistInvariant_of_laws (turnLaw A T)
    (cutLaw hcut (cutEnds hA) (tubeStep A) (fingerStep A T))

end Lasagna.TwistModel

end
