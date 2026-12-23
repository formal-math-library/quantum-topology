import Canon.Lemmas.Hyperbolic.Rigidity.IsometryLimit
import Canon.Lemmas.Links.Hyperbolic.Busemann
import Canon.Lemmas.Links.Proofs.Hyperbolic.SphereAtInfinity

/-!
# The limit of the ratio of two distances at the sphere at infinity

As a point `y` of hyperbolic space tends to a point `ξ` of the sphere at infinity, the ratio
`cosh d(x, y) / cosh d(e, y)` has a limit, for which `Hyperbolic.HalfSpaceModel.boundaryRatio` is a
formula; here `e` is the point of height one over the origin. It is the exponential of the Busemann
function `Published.Hyperbolic.busemann` of `ξ` that vanishes at `e`.

## Main results

* `Published.Links.BoundaryRatio.boundaryRatio_eq`: the formula is the exponential of the Busemann
  function.
* `Published.Links.BoundaryRatio.busemann_eq`: the Busemann functions that vanish at other points.
-/

open Hyperbolic (HalfSpaceModel)
open Hyperbolic.HalfSpaceModel (boundaryRatio tendsto_boundaryRatio)

namespace Published.Links.BoundaryRatio

variable {n : ℕ}

/-- **The boundary ratio is the exponential of a Busemann function**:
`Hyperbolic.HalfSpaceModel.boundaryRatio` is the exponential of `Published.Hyperbolic.busemann`,
normalised at the point of height one over the origin. -/
theorem boundaryRatio_eq (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) (x : HalfSpaceModel n) :
    boundaryRatio ξ x = Real.exp (Hyperbolic.busemann ξ (Hyperbolic.point 0 1 one_pos) x) := by
  rw [Hyperbolic.exp_busemann]
  have h := tendsto_boundaryRatio ξ x
  rw [SphereAtInfinity.boundaryNhds] at h
  exact tendsto_nhds_unique h (Hyperbolic.tendsto_cosh_div_cosh ξ x (Hyperbolic.point 0 1 one_pos))

/-- The Busemann function that vanishes at a point `o` is the logarithm of a quotient of two
boundary ratios. -/
theorem busemann_eq (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) (o x : HalfSpaceModel n) :
    Hyperbolic.busemann ξ o x = Real.log (boundaryRatio ξ x / boundaryRatio ξ o) := by
  rw [boundaryRatio_eq, boundaryRatio_eq, Hyperbolic.exp_busemann, Hyperbolic.exp_busemann,
    div_div_div_cancel_right₀ (Hyperbolic.horoLevel_pos _ _).ne', Hyperbolic.busemann_eq_log]

end Published.Links.BoundaryRatio
