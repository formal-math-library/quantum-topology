import Canon.Bordism.Category
import Canon.Manifold.Orientation.Sphere

/-!
# The sphere as a closed oriented surface

The unit sphere `Sⁿ` with its standard orientation is a closed oriented manifold, and it has a
fundamental cycle, the boundary of a simplex projected radially.  The first real cohomology of
the sphere `S²` vanishes, so its intersection form is zero and every subspace of the first
cohomology, that is the zero subspace, is Lagrangian.

## Main definitions

* `BordismB.ClosedOrientedManifold.sphere n`: the sphere `Sⁿ` as a closed oriented manifold.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

namespace ClosedOrientedManifold

open _root_.BordismB.ClosedOrientedManifold

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹` with its standard orientation, as a closed oriented
manifold. -/
def sphere (n : ℕ) : ClosedOrientedManifold n where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  orientation := Manifold.sphereOrientation n

/-- The sphere has a point. -/
instance nonempty_sphere_carrier (n : ℕ) : Nonempty (sphere n).carrier :=
  ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)⟩

end ClosedOrientedManifold

end FurtherProofs.DInvariant.BordismB
