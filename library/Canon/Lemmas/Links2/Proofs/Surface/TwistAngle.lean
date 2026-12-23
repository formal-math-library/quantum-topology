import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleTwist
import Canon.Published2.DehnTwist.Band

/-!
# The rotation of a Dehn twist

`Canon.AngleTwist.annulusTwist` is the rotation of a Dehn twist of an annulus, as a function of a
transverse coordinate `r` that runs from `-1` to `1`.  The official rotation
`Published2.DehnTwist.Profile.turn` is a function of the height `t` in the band, between `0` and
`1`, and of the angle function of the twist.  They agree at `r = 2 t - 1`.

## Main results

* `stepProfile`: the angle function.
* `annulusTwist_eq_turn`: the rotations agree.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Published2.Links.TwistAngle

/-- The step function of the twists along bands, as an angle function of the height `t`. -/
def stepProfile : DehnTwist.Profile where
  toFun t := Canon.Band.step (2 * t - 1)
  contDiff := Canon.Band.contDiff_step.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  monotone _ _ h := Real.smoothTransition.monotone (by linarith)
  eq_zero := ⟨1 / 4, by norm_num, fun _ h => Canon.AngleTwist.step_of_le (by linarith)⟩
  eq_one := ⟨3 / 4, by norm_num, fun _ h => Canon.AngleTwist.step_of_ge (by linarith)⟩

/-- **The rotation of a Dehn twist**, at each value `r` of the transverse coordinate, is the
official one of the angle function `stepProfile` at the height `(r + 1) / 2`. -/
theorem annulusTwist_eq_turn (r : ℝ) :
    Canon.AngleTwist.annulusTwist r = stepProfile.turn ((r + 1) / 2) := by
  rw [Canon.AngleTwist.annulusTwist, DehnTwist.Profile.turn]
  show _ = Circle.exp (2 * Real.pi * Canon.Band.step (2 * ((r + 1) / 2) - 1))
  congr 3
  ring

end Published2.Links.TwistAngle

end
