import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Published2.OrientationCover

/-!
# The canonical orientation of the orientation covering

The proofs orient the orientation covering of a manifold at the point `(x, o)` by `o` itself, all
tangent spaces being the model vector space.  This is the official orientation, which takes `o` back
along the differential of the projection.

## Main result

* `Published2.Links.OrientationCover.orientation_eq`.
-/

open scoped Manifold
open Module

namespace Published2.Links.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The official canonical orientation of the orientation covering is the tautological one of the
proofs. -/
theorem orientation_eq : (Published2.OrientationCover.orientation :
    Manifold.Orientation I (Published2.OrientationCover I M)) =
      (Manifold.TwistedIBundle.Cover.orientation :
        Manifold.Orientation I (Manifold.TwistedIBundle.Cover I M)) := by
  refine (Manifold.Orientation.mk.injEq ..).mpr (funext fun ξ => ?_)
  have h : ((Published2.OrientationCover.isLocalDiffeomorph_proj 1).mfderivToContinuousLinearEquiv
      one_ne_zero ξ).toLinearEquiv = LinearEquiv.refl ℝ E := LinearEquiv.ext fun v =>
    DFunLike.congr_fun (Manifold.TwistedIBundle.Cover.mfderiv_proj (I := I) ξ) v
  rw [h]
  exact DFunLike.congr_fun (Orientation.map_refl (Fin (finrank ℝ E))) _

end Published2.Links.OrientationCover
