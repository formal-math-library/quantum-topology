/-
The model twists of the strip over an annulus: the notion of the proofs and the official shear.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.Port
import Canon.Published2.DehnTwist.Shear

/-!
# The shear over a Dehn twist

The model twist of the plane in the proofs is `(x, s) ↦ (x + n h(s), s)`, where `h` rises from `0`
to `1` between the heights `-1/2` and `1/2`. In the heights `t = 1/2 + s/3`, for which the open
annulus `ℝ / ℤ × ℝ` contains the official annulus `0 ≤ t ≤ 1`, it is the official shear
`Published2.DehnTwist.Profile.shear` with the angle function `h`.

## Main results

* `Published2.Links.DehnTwist.shear_heightEquiv`: the shear `Canon.Band.shear`.
* `Published2.Links.DehnTwist.port_shear_heightEquiv`: its copy `Port.Band.shear`.
-/

namespace Published2.Links.DehnTwist

/-- The change of heights `s = 3 (t - 1/2)` of the plane. -/
noncomputable def heightEquiv : ℝ × ℝ ≃ ℝ × ℝ where
  toFun q := (q.1, 3 * (q.2 - 1 / 2))
  invFun q := (q.1, q.2 / 3 + 1 / 2)
  left_inv q := Prod.ext rfl (by ring)
  right_inv q := Prod.ext rfl (by ring)

/-- **The shears agree.**  For every number of turns `n` the change of heights carries the official
shear, with the angle function of the proofs, to the model twist `Canon.Band.shear n`. -/
theorem shear_heightEquiv (n : ℤ) (q : ℝ × ℝ) :
    Canon.Band.shear n (heightEquiv q) = heightEquiv (stepProfile.shear n q) :=
  rfl

/-- For every number of turns `n` the change of heights carries the official shear, with the angle
function of the proofs, to the model twist `Port.Band.shear n`. -/
theorem port_shear_heightEquiv (n : ℤ) (q : ℝ × ℝ) :
    Port.Band.shear n (heightEquiv q) = heightEquiv (stepProfile.shear n q) :=
  rfl

end Published2.Links.DehnTwist
