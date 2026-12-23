import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.UnitFramedBracket

/-!
# Shifting the framing of a surgery

Along a tube twisted `k` times the surgery with coefficient `a` is the surgery with coefficient
`a + k` along the tube itself, so the longitudes `0` and `μ + λ` of twisted tubes give the pairs
of consecutive integral surgeries.  The integral surgeries on a knot in the three-sphere with
non-zero slope are rational homology spheres with first homology of the order of the slope.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff`: the shift of
  the coefficient. -/

open scoped Manifold ContDiff

open Metric Manifold3 FurtherProofs.DInvariant.Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Surgery with coefficients `p / q` along a tube twisted `k` times is surgery with coefficients
`(p + k q) / q` along the tube. -/
theorem isOrientedDehnSurgery_of_twist {k p q : Fin 1 → ℤ}
    (h : IsOrientedDehnSurgery oY (T.twist k) p q oM) :
    IsOrientedDehnSurgery oY T (fun i => p i + k i * q i) q oM := by
  obtain ⟨hM, hT, e, g, r, s, he, hes, hor, hgs, hgo, hcov, hdet, hglue⟩ := h
  refine ⟨hM, fun i => (Knot.Tube.twist_preserves_iff k).1 (hT i), e, g,
    fun i => r i + k i * s i, s, he, hes, hor, hgs, hgo, hcov, fun i => ?_,
    (SurgeryData.glue_twist_iff T k p q r s).1 hglue⟩
  have := hdet i
  simp only
  linarith

/-- **The shift of an integral coefficient.**  Surgery with coefficient `a` along a tube twisted
`k` times is surgery with coefficient `a + k` along the tube. -/
theorem isOrientedDehnSurgery_twist_iff (a k : ℤ) :
    IsOrientedDehnSurgery oY (T.twist fun _ => k) (fun _ => a) (fun _ => 1) oM ↔
      IsOrientedDehnSurgery oY T (fun _ => a + k) (fun _ => 1) oM := by
  refine ⟨fun h => by simpa using isOrientedDehnSurgery_of_twist h, fun h => ?_⟩
  exact IsOrientedDehnSurgery.twist (k := fun _ => k) (p := fun _ => a) (by simpa using h)

end FurtherProofs.DInvariant.FloerAnalysis.Surgery
