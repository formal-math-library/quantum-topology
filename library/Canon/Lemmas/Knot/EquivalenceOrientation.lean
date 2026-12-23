/-
The equivalence of oriented knots does not depend on the orientation of the 3-sphere.
-/
import Canon.Knot.HomeomorphEquivalence
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap

/-!
# Equivalence of oriented knots for either orientation of the 3-sphere

## Main results

* `Knot.homeomorphEquivalent_iff_of_orientation`: a homeomorphism that preserves one orientation of
  the 3-sphere preserves the other one too, so either of them gives the same equivalence of knots.
-/

open Metric
open scoped Manifold

namespace Knot

/-- Two knots are equivalent exactly when a homeomorphism that preserves the orientation `o` of the
3-sphere carries the first onto the second with its orientation, whichever `o` is. -/
theorem homeomorphEquivalent_iff_of_orientation
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    HomeomorphEquivalent k k' ↔
      ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        o.HomeomorphPreserves o h ∧ CarriesOrientation h k k' := by
  rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with rfl | rfl
  · exact Iff.rfl
  · exact exists_congr fun h => and_congr_left fun _ =>
      Manifold3.homeomorphPreserves_neg_iff.symm

end Knot
