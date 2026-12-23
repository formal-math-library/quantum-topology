/-
The complex orientation of a Riemann surface with boundary in terms of a basis.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation

/-!
# The complex orientation and the standard basis

## Main result

* `SkeinCount.orientation_apply`: the orientation is that of the standard basis of the half-plane in
  the other order.
-/

open Module
open scoped Manifold

namespace SkeinCount

/-- The complex orientation is that of the standard basis of the half-plane in the other order. -/
theorem orientation_apply {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] (p : S) : (BorderedRiemannSurface.orientation S).toFun p =
      (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation :=
  congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp [planeBasis])

end SkeinCount
