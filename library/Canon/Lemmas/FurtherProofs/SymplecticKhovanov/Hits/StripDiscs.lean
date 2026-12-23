/-
Discs in the plane of the strip.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Discs in the plane of the strip

The distance of points of the strip is that of complex numbers.

## Main results

* `SeidelSmith.continuous_distFrom`, `SeidelSmith.isCompact_distFrom_le`
-/

open Set Metric HeegaardFloer

namespace SeidelSmith

/-- The distance in the plane of the strip. -/
theorem distFrom_eq_dist (c q : ℝ × ℝ) : StripRep.distFrom c q =
    dist (Complex.equivRealProdCLM.symm q) (Complex.equivRealProdCLM.symm c) :=
  (dist_eq_norm _ _).symm

/-- The distance is continuous. -/
theorem continuous_distFrom (c : ℝ × ℝ) : Continuous (StripRep.distFrom c) :=
  (Complex.equivRealProdCLM.symm.continuous.sub continuous_const).norm

/-- Closed discs are compact. -/
theorem isCompact_distFrom_le (c : ℝ × ℝ) (r : ℝ) : IsCompact {q | StripRep.distFrom c q ≤ r} := by
  convert (isCompact_closedBall (Complex.equivRealProdCLM.symm c) r).image
    Complex.equivRealProdCLM.continuous using 1
  ext q
  simp only [mem_ofPred_eq, distFrom_eq_dist, mem_image, mem_closedBall]
  refine ⟨fun h => ⟨_, h, by simp⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  rwa [ContinuousLinearEquiv.symm_apply_apply]

end SeidelSmith
