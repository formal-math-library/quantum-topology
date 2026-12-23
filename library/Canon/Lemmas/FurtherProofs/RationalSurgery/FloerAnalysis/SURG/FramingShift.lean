/-
Twisted tubes and the integral surgeries on a knot in the three-sphere.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# Shifting the framing of a surgery

Along a tube twisted `k` times the surgery with coefficient `a` is the surgery with coefficient
`a + k` along the tube itself, so the longitudes `0` and `μ + λ` of twisted tubes give the pairs
of consecutive integral surgeries.  The integral surgeries on a knot in the three-sphere with
non-zero slope are rational homology spheres with first homology of the order of the slope.

## Main results

* `FloerAnalysis.Surgery.exists_isOrientedDehnSurgery_int`: integral surgeries exist, closed.
-/

open scoped Manifold ContDiff
open Metric Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K}

/-- On a closed oriented manifold every integral surgery along a positively oriented tube is a
closed oriented manifold. -/
theorem exists_isOrientedDehnSurgery_int {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    (hT : T.PreservesOrientation oY) (a : ℤ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery oY T (fun _ => a) (fun _ => 1) oN := by
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery ⟨Y, oY⟩ T hT
    (p := fun _ => a) (q := fun _ => 1) fun _ => isCoprime_one_right
  exact ⟨N.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    N.orientation, hN⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
