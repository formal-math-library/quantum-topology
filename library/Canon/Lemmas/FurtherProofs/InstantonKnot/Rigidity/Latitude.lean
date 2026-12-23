/-
The circles of latitude on the projective plane, with flat metrics and connections near them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OneGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Line

/-!
# The circles of latitude

The circles of latitude of a line in the projective plane are the orbits of a rotation.  Each has a
tube with coordinates, and in the tube the metric of Fubini and Study and the standard connection of
the odd bundle are changed so that they become flat near the circle.

## Main definitions

* `FurtherProofs.InstantonKnot.latitudeFrame`, `FurtherProofs.InstantonKnot.latitudeBundle`: the
  projective plane and the odd bundle.
* `FurtherProofs.InstantonKnot.latitudeMap`, `FurtherProofs.InstantonKnot.latitudeCoord`: the
  coordinates.
* `FurtherProofs.InstantonKnot.IsFrozen`: the metric which is flat near the circle.
* `FurtherProofs.InstantonKnot.latitudeConnection`: the connection which is flat near the circle.
-/

open scoped Manifold Quaternion
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The projective plane with a gauge about every circle of latitude. -/
abbrev latitudeFrame : MetricFrame (𝓡 4) ProjectivePlane 4 := latitudeCover.toMetricFrame (by simp)

/-- The odd bundle on the projective plane, with the standard connection. -/
abbrev latitudeBundle : QuaternionBundle latitudeFrame :=
  (latitudeCover.line (by simp)).toQuaternionBundle

/-- The rotation along the circles of latitude. -/
def latitudeTurn (s : ℝ) (x : ProjectivePlane) : ProjectivePlane :=
  let z := toR4.symm (ProjectivePlane.chartFun 0 x)
  ProjectivePlane.chartInv 0 (toR4 (Complex.exp (2 * s * Complex.I) * z.1, z.2))

/-- The slice through the circle of latitude `t`. -/
def latitudePoint (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ProjectivePlane :=
  let a := t - latitudeScale t * y 0
  let c := 1 - a - latitudeScale t * (y 1 ^ 2 + y 2 ^ 2)
  ProjectivePlane.chartInv 0 (toR4 (√(a / c), √(latitudeScale t / c) * (y 2 + y 1 * Complex.I)))

/-- The coordinates about the circle of latitude `t`, which rotate the slice. -/
def latitudeMap (t : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 3)) : ProjectivePlane :=
  latitudeTurn v.1 (latitudePoint t v.2)

/-- The place in the slice. -/
def latitudeCoord (t : ℝ) (x : ProjectivePlane) : EuclideanSpace ℝ (Fin 3) :=
  let u := latitudeCover.lift none x planeBasis.point
  !₂[(t - ‖u 1‖ ^ 2) / latitudeScale t, (u 2).im / √(latitudeScale t),
    (u 2).re / √(latitudeScale t)]

/-- The tube of radius `r` about the circle of latitude `t`. -/
def latitudeTube (t r : ℝ) : Set ProjectivePlane :=
  latitudeCover.source none ∩ {x | ‖latitudeCoord t x‖ ≤ r}

/-- The change of the metric which makes the tube of radius `2 * R` flat, and which is trivial off
the tube of radius `4 * R`. -/
structure IsFrozen (t R : ℝ) (G : latitudeFrame.Stretch) : Prop where
  turned_eq {x : ProjectivePlane} : x ∈ latitudeTube t (4 * R) →
    G.turned none x = frozenMatrix t R (latitudeCoord t x)
  eq_one {x : ProjectivePlane} : x ∉ latitudeTube t (4 * R) → G.toFun x = 1

/-- The difference of the standard connection and the connection which is flat in the tube of radius
`R / 2`, for the metric `G`. -/
def latitudeConnection (G : latitudeFrame.Stretch) (t R : ℝ) :
    ProjectivePlane → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  (latitudeBundle.stretch G).forms.ofGauge none (latitudeTube t R) fun x =>
    tubeForm t R (latitudeCoord t x)

end FurtherProofs.InstantonKnot
