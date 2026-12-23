/-
Functions on the 3-sphere with the same cone points.
-/
import Canon.InstantonFloer.ArcLink
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Functions on the 3-sphere with the same cone points

The orbifold that belongs to a link in the 3-sphere is built from a complex function which vanishes
on the link.  Two functions give isomorphic orbifolds near a point if they differ by a smooth factor
without zeros, or if one differs in this way from the conjugate of the other.

## Main definition

* `FurtherProofs.Orbifold.IsConicalAt`.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Metric SingularInstanton

namespace FurtherProofs.Orbifold

/-- The function `f` on the 3-sphere is `ζ` or its conjugate near `x`, times a smooth function which
does not vanish. -/
def IsConicalAt (ζ : ℍ[ℝ] → ℂ) (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∃ a : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ,
    (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ a y) ∧ a x ≠ 0 ∧
      ((∀ᶠ y in 𝓝 x, f y = a y * ζ (toQuaternion y.1)) ∨
        ∀ᶠ y in 𝓝 x, f y = a y * conj (ζ (toQuaternion y.1)))

end FurtherProofs.Orbifold
