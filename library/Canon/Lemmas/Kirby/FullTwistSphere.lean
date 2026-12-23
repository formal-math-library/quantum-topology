/-
Full twists of the 3-sphere about a great circle.
-/
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold3.UnknotSurgery
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Full twists of the 3-sphere about a great circle

## Main definitions and results

* `Kirby.fullTwistSphere`
* `Kirby.fullTwist_eq_twistFun`
* `Kirby.fullTwistSphere_eq_twistMap`
* `Kirby.fullTwistSphere_fullTwistSphere`
* `Kirby.contMDiffAt_fullTwistSphere`
* `Kirby.preservesAt_fullTwistSphere`
* `Manifold3.UnknotSurgery.phase_eq_exp_arg`
-/

section

/-!
## Full twists of the 3-sphere

The map `Kirby.fullTwist m` of `ℝ⁴ = ℂ²` keeps the norm, so it restricts to a map
`Kirby.fullTwistSphere m` of the unit sphere into itself.  Off the great circle `z₂ = 0` it is
the twist `(z, w) ↦ (z (w/|w|)^m, w)` of `Manifold3.UnknotSurgery`; hence it is smooth there and
preserves every orientation of the sphere.  On the great circle it is the identity and, for
`m ≠ 0`, it is not continuous.

### Main results

* `Kirby.fullTwist_eq_twistFun`: off the plane `z₂ = 0`, `m` full twists are the twist
  `(z, w) ↦ (z (w/|w|)^m, w)`.
* `Kirby.fullTwistSphere`: `m` full twists as a map of the 3-sphere.
* `Kirby.contMDiffAt_fullTwistSphere`, `Kirby.preservesAt_fullTwistSphere`: off the great circle
  the full twists are smooth and preserve orientation.
-/

open scoped Manifold ContDiff
open Metric

namespace Manifold3.UnknotSurgery

/-- The phase of a non-zero complex number is `e^{i arg w}`. -/
theorem phase_eq_exp_arg {w : ℂ} (hw : w ≠ 0) :
    phase w = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
  unfold phase
  have h : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  rw [div_eq_iff h, mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

end Manifold3.UnknotSurgery

namespace Kirby

open Knot.SphereTube Manifold3.UnknotSurgery

/-- Off the plane `z₂ = 0`, `m` full twists are the twist `(z, w) ↦ (z (w/|w|)^m, w)`. -/
theorem fullTwist_eq_twistFun (m : ℤ) {y : EuclideanSpace ℝ (Fin 4)} (hy : wCoord y ≠ 0) :
    fullTwist m y = twistFun (-m) y := by
  unfold twistFun
  rw [neg_neg, phase_eq_exp_arg hy, ← Complex.exp_int_mul]
  have he : Complex.exp ((m : ℂ) * ((Complex.arg (wCoord y) : ℂ) * Complex.I)) =
      ⟨Real.cos ((m : ℝ) * Complex.arg (wCoord y)),
        Real.sin ((m : ℝ) * Complex.arg (wCoord y))⟩ := by
    have h1 : (m : ℂ) * ((Complex.arg (wCoord y) : ℂ) * Complex.I) =
        ((((m : ℝ) * Complex.arg (wCoord y) : ℝ)) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1]
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re _
    · exact Complex.exp_ofReal_mul_I_im _
  rw [he]
  ext i
  fin_cases i
  · simp [fullTwist, ofCoords, zCoord, wCoord]
    ring
  · simp [fullTwist, ofCoords, zCoord, wCoord]
    ring
  · simp [fullTwist, ofCoords, zCoord, wCoord]
  · simp [fullTwist, ofCoords, zCoord, wCoord]

/-- `m` full twists about the great circle `z₂ = 0`, as a map of the 3-sphere into itself. -/
noncomputable def fullTwistSphere (m : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨fullTwist m x, mem_sphere_zero_iff_norm.2 ((norm_fullTwist m x).trans (norm_coe_S3 x))⟩

/-- Off the great circle, `m` full twists of the sphere are the twist
`(z, w) ↦ (z (w/|w|)^m, w)` of the complement of the circle. -/
theorem fullTwistSphere_eq_twistMap (m : ℤ) (x : greatCircle.complement) :
    fullTwistSphere m x = twistMap (-m) x :=
  Subtype.ext (fullTwist_eq_twistFun m (wCoord_ne_zero x))

/-- `m` full twists after `m'` full twists of the sphere are `m + m'` full twists. -/
theorem fullTwistSphere_fullTwistSphere (m m' : ℤ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    fullTwistSphere m (fullTwistSphere m' x) = fullTwistSphere (m + m') x :=
  Subtype.ext (fullTwist_fullTwist m m' x)

/-- Off the great circle the full twists of the sphere are smooth. -/
theorem contMDiffAt_fullTwistSphere (m : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ greatCircle.complement) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fullTwistSphere m) x :=
  Manifold.contMDiffAt_of_eq_on_opens (contMDiff_twistMap (-m))
    (fun y : greatCircle.complement => fullTwistSphere_eq_twistMap m y) ⟨x, hx⟩

/-- Off the great circle the full twists of the sphere preserve every orientation of the
sphere. -/
theorem preservesAt_fullTwistSphere (m : ℤ)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ greatCircle.complement) :
    o.PreservesAt o (fullTwistSphere m) x :=
  Manifold.Orientation.preservesAt_of_eq_on_opens (o.restrictOpens_preserves _)
    (twistMap_preserves (-m) o) ((contMDiff_twistMap (-m)).of_le (by simp))
    (fun y : greatCircle.complement => fullTwistSphere_eq_twistMap m y) ⟨x, hx⟩

end Kirby

end
