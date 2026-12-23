import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.Sphere

/-!
# Torus curves in the 3-sphere

The curve `t ↦ (r₁ e^{imt}, r₂ e^{int})` with `r₁² + r₂² = 1` lies on the 3-sphere. It is a knot
when both radii are non-zero and `m`, `n` are coprime, and also when one radius is non-zero and the
corresponding integer is `±1`. When the radii move smoothly through pairs for which the curve is a
knot, the knots at the two ends are isotopic:
`FurtherProofs.DInvariant.Knot.Link.isotopic_of_torusPoint_family`.

The standard tube `(t, w) ↦ (e^{it}, w) / √(1 + |w|²)` of the great circle `t ↦ (e^{it}, 0)` has
the Clifford torus `|z₁| = |z₂|` as its boundary torus.  The curve `t ↦ (q t, e^{ipt})` of the
solid torus is carried to the curve `t ↦ (e^{iqt}, e^{ipt}) / √2`, which is the torus knot
`Knot.torusKnot p q`.

## Main results

* `FurtherProofs.DInvariant.Knot.SphereTube.greatCircle_eq_unknot_toSphere`: the great circle is
  the image in the 3-sphere of the round circle of `ℝ³`.
* `FurtherProofs.DInvariant.Knot.SphereTube.preservesOrientation_tube`: the standard tubes of the
  great circle preserve the orientation of the 3-sphere. -/

open scoped Manifold ContDiff

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Knot.SphereTube

open _root_.Knot _root_.Knot.SphereTube

/-- The great circle of the 3-sphere is the image of the round circle of `ℝ³` under the inverse
stereographic projection. -/
theorem greatCircle_eq_unknot_toSphere : greatCircle = unknot.toSphere := by
  refine Link.ext fun i t => Subtype.ext ?_
  rw [coe_greatCircle, Link.coe_unknot_toSphere_apply]

/-- The standard tubes of the great circle, with any number of twists, preserve orientation, for
the standard orientation of the 3-sphere. -/
theorem preservesOrientation_tube (k : ℤ) :
    (tube k).PreservesOrientation (Manifold.sphereOrientation 3) :=
  (Tube.preservesOrientation_sphere_iff (tube k)).2 fun i x => frameDet_tube_pos k i x

end FurtherProofs.DInvariant.Knot.SphereTube
