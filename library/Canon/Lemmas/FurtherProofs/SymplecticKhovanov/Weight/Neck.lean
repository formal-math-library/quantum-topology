/-
The coordinate of the strip on the bigon and the necks at the points of its edges.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Naturality
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Setting
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# The bigon as a strip, and its necks

The bigon between the real axis and the unit circle of a plane is a strip.  A half annulus about a
point of its edge is a long strip, too, a neck.

## Main definitions

* `SeidelSmith.bigonCoordinate`: the coordinate of the strip on the bigon.
* `SeidelSmith.neckMap`: the half annuli about the point `0` of the strip, as strips.
-/

noncomputable section

namespace SeidelSmith

/-- The coordinate `t + i s` of the strip at the points of the bigon. -/
def bigonCoordinate (ζ : puncturedPlane) : ℂ :=
  1 - 2 * Complex.I / Real.pi * Complex.log ((1 - ζ.1 0) / (1 + ζ.1 0))

/-- The map `t + i s ↦ -i exp (i π (t + i s))` of the strip to the right half plane without `0`,
in coordinates. -/
def neckMap (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-(Real.pi * q.2)) * Real.sin (Real.pi * q.1),
    -(Real.exp (-(Real.pi * q.2)) * Real.cos (Real.pi * q.1)))

end SeidelSmith
