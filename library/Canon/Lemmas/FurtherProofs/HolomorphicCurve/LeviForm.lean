/-
The Levi form of a function for an almost complex structure on a vector space.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic

/-!
# The Levi form

The Laplacian of a function along a holomorphic curve is the value of its Levi form at the
derivative of the curve.  A function whose Levi form is positive on the complex tangent spaces of
its level sets has no maximum inside a curve on which it is not constant.

## Main definitions

* `HolomorphicCurve.leviForm J f x v`: the Levi form of `f`.
* `HolomorphicCurve.IsConvexAt J f x`: it is positive on the complex tangent space of the level set.
-/

namespace HolomorphicCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Levi form of a function `f`: the value of the exterior derivative of the form `-df ∘ J` at
`v` and `J v`. -/
noncomputable def leviForm (J : E → E →L[ℝ] E) (f : E → ℝ) (x v : E) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y (J y v)) x (J x v) -
    fderiv ℝ (fun y => fderiv ℝ f y (J y (J x v))) x v

/-- The level set of `f` through `x` is strictly convex for `J` at `x`, seen from below. -/
def IsConvexAt (J : E → E →L[ℝ] E) (f : E → ℝ) (x : E) : Prop :=
  ∀ v ≠ 0, fderiv ℝ f x v = 0 → fderiv ℝ f x (J x v) = 0 → 0 < leviForm J f x v

end HolomorphicCurve
