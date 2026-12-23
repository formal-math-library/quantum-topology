/-
The sheets and fields along which the tube of a triple sheet is cut.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Profile
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Model
import Canon.Lemmas.Lasagna.TwoHandle.Twist.TripleSheet

/-!
# The sheets of the cut

In the coordinates of a strand and a pair the born pair is the band over which
`x (x - 1) + bornTerm u = 0`, and the finger is the sphere over which
`x (x - 1) + fingerTerm w = 0`; both are the lanes `0` and `1` near the middle of the tube, where a
plane chart carries the model of the cut.  One field serves both: parallel on the band and on the
sphere, turning on the strand and that of the model at the tube.

## Main definitions

* `Lasagna.TwistModel.bornFn`, `Lasagna.TwistModel.fingerFn`: the sheets after the cut.
* `Lasagna.TwistModel.sheetOver B R τ`: the sheet `B` with the neck of profile `R` put in.
* `Lasagna.TwistModel.cutCoord ε`: the chart of the model.
* `Lasagna.TwistModel.cutBaseField`, `Lasagna.TwistModel.cutField`: the fields.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet BornSphere

/-- The bump of the tube, narrowed: `1 - 4‖y‖²` in the plane chart `neckPoint` near its middle. -/
def neckBump (w : ℂ) : ℝ := capFun (16 * bump w - 15)

/-- The plane chart of the model: `1 - bump = ‖y‖² / 4`. -/
def neckPoint (y : ℂ) : ℂ :=
  let c : ℝ := y.im / 2 / Real.sqrt (1 - (y.re / 2) ^ 2)
  (Real.sqrt (53 / 40 + 43 / 200 * (y.re / 2)) : ℂ) *
    ⟨2 * c ^ 2 - 1, -(2 * c * Real.sqrt (1 - c ^ 2))⟩

/-- Its inverse. -/
def neckCoord (w : ℂ) : ℂ :=
  let a : ℝ := (‖w‖ ^ 2 - 53 / 40) / (43 / 200)
  ⟨2 * a, 2 * Real.sqrt (1 - a ^ 2) * (-w.im / Real.sqrt (2 * ‖w‖ * (‖w‖ - w.re)))⟩

/-- The weight of the neck: `1` where `bump ≥ 3/4`, none where `bump ≤ 5/8`. -/
def cutWeight (w : ℂ) : ℝ := rise (5 / 8) (1 / 8) (bump w)

/-- The sheet `B` with the neck of profile `R`, the bump scaled by `τ`, put in. -/
def sheetOver (B : Slice → ℝ) (R : ℝ → ℝ) (τ : ℝ) (q : Slice) : ℝ :=
  B q + cutWeight q.1 * ((q.2 - 1) * (R (3 * q.2 + 3 / 2) - 1 + τ * neckBump q.1) - B q)

/-- The change of the radius which makes the band straight above `31/32`, up to the radius
`3/4`. -/
def bornGrowth (ρ : ℝ) : ℝ := ρ * (1 + 7 / 24 * rise (3 / 5) (3 / 25) ρ)

/-- The depth of the straightened born pair at `u`. -/
def bornLag (u : ℝ) : ℝ := bornBend (4 * (1 - bornGrowth (2 - root u)))

/-- The constant term of the band: `x (1 - x)` at the two lanes, above `1/4` beyond the birth. -/
def bornTerm (u : ℝ) : ℝ := bornLag u / (2 * (1 + bornLag u)) + 2 * rise (49 / 25) (2 / 25) u

/-- The born band and the strand, the root `-1` being straight. -/
def bornFn (q : Slice) : ℝ :=
  (1 - rise (43 / 20) (7 / 100) (‖q.1‖ ^ 2)) *
      (q.2 ^ 3 - (1 - bornTerm (‖q.1‖ ^ 2)) * q.2 + bornTerm (‖q.1‖ ^ 2)) +
    rise (43 / 20) (7 / 100) (‖q.1‖ ^ 2) * ((q.2 + 1) ^ 3 + (q.2 + 1))

/-- The constant term of the sphere: none near the tube. -/
def fingerTerm (w : ℂ) : ℝ := fall (5 / 8) (1 / 40) (bump w)

/-- The finger's sphere and the strand. -/
def fingerFn (q : Slice) : ℝ := (q.2 + 1) * (q.2 * (q.2 - 1) + fingerTerm q.1)

/-- The chart of the model in the coordinates of the sheets. -/
def cutCoord (ε : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (neckPoint p.1, ⟨4 / 3 * p.2.re - 1 / 2, ε * p.2.im⟩)

/-- The sides of the model: the strand vertical, the band parallel. -/
def cutVec (Φ : ℂ → ℂ) (ε : ℝ) (b : Bool) : ℂ :=
  if b then ⟨3 / 4 * (laneVec Φ 0).re, ε * (laneVec Φ 0).im⟩ else ⟨0, ε⟩

/-- The vector on the strand: `laneVec` after `p` turns inside and `q` outside, vertical at the
tube. -/
def strandVec (Φ : ℂ → ℂ) (p q : ℤ) (w : ℂ) : ℂ :=
  let t := rise (1 / 4) (1 / 4) (bump w)
  let f := fall (3 / 2) (1 / 4) (‖w‖ ^ 2)
  ((1 - t) * ‖laneVec Φ (-1)‖ + t) •
    angleDir ((1 - t) * (laneAngle 1 (laneVec Φ (-1)) + 2 * Real.pi * (f * q + (1 - f) * p)))

/-- The field off the tube: turning on the strand, parallel on the band. -/
def cutBaseField (Φ : ℂ → ℂ) (p q : ℤ) (y : Slice) : ℂ × ℂ :=
  ((0 : ℂ), (1 - rise (-(3 / 4)) (1 / 2) y.2) • strandVec Φ p q y.1 +
    rise (-(3 / 4)) (1 / 2) y.2 • laneVec Φ y.2)

/-- The field of the model carried by its chart. -/
def pushModel (Φ : ℂ → ℂ) (ε : ℝ) (θ : Bool → ℝ) (y : Slice) : ℂ × ℂ :=
  let m := modelField θ (cutVec Φ ε) (neckCoord y.1, 3 / 4 * (y.2 + 1 / 2))
  (fderiv ℝ neckPoint (neckCoord y.1) m.1, ⟨4 / 3 * m.2.re, ε * m.2.im⟩)

/-- The field of the sheets with a tube: that of the model about the lanes `-1` and `0`. -/
def cutField (Φ : ℂ → ℂ) (ε : ℝ) (θ : Bool → ℝ) (p q : ℤ) (y : Slice) : ℂ × ℂ :=
  (1 - cutWeight y.1 * fall (9 / 10) (1 / 5) y.2) • cutBaseField Φ p q y +
    (cutWeight y.1 * fall (9 / 10) (1 / 5) y.2) • pushModel Φ ε θ y

end Lasagna.TwistModel

end
