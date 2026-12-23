/-
Glued curves as seen from either story.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.Stories
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Sequence

/-!
# The two ends of a long neck

Curves glued over ever longer necks, moved up by half the length, have twists that tend to that of
the first story; moved down they have twists that tend to that of the second one.

## Main definitions

* `BorderedFloer.Isotopy.TwoStories.firstSequence`: the twists moved up.
* `BorderedFloer.Isotopy.TwoStories.secondSequence`: the twists moved down.
-/

open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.TwoStories

variable {k : ℕ} {Z : PointedMatchedCircle k} (S : TwoStories Z) {s : ℕ → ℝ}

/-- The twists of curves glued over ever longer necks, as seen from the first story. -/
abbrev firstSequence (hs : Tendsto s atTop atTop) : TwistedSequence Z where
  toTwistedDiagram := S.first
  twists n := ((S.glued (s n)).shift (s n)).twist
  connected_supports n := ((S.glued (s n)).shift (s n)).connected_support
  frees_below n := ((S.glued (s n)).shift (s n)).free_below
  eventually_eq R := by
    filter_upwards [hs.eventually S.eventually_first, hs.eventually_ge_atTop R] with n h hn z hz a
    exact h z (by linarith [le_abs_self z.im]) a

/-- And as seen from the second story. -/
abbrev secondSequence (hs : Tendsto s atTop atTop) : TwistedSequence Z where
  toTwistedDiagram := S.second
  twists n := ((S.glued (s n)).shift (-s n)).twist
  connected_supports n := ((S.glued (s n)).shift (-s n)).connected_support
  frees_below n := ((S.glued (s n)).shift (-s n)).free_below
  eventually_eq R := by
    filter_upwards [hs.eventually S.eventually_second, hs.eventually_ge_atTop R] with n h hn z hz a
    refine (congrArg (S.gluedTwist (s n) · a) ?_).trans (h z (by linarith [neg_abs_le z.im]) a)
    push_cast
    ring

end BorderedFloer.Isotopy.TwoStories
