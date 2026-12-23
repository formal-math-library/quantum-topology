/-
A bump function of the times of a loop.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A bump function of the time

The times of a loop that are used lie in a bounded interval.  A bump function is one there.

## Main definition

* `FurtherProofs.InstantonKnot.Official.timeBump`
-/

open Set

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- A bump function of the times that are used. -/
def timeBump : ContDiffBump (2 * Real.pi) where
  rIn := 3 * Real.pi
  rOut := 7 / 2 * Real.pi
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.pi_pos]

/-- The bump function is one at the times that are used. -/
theorem timeBump_eq_one {t : ℝ} (ht : t ∈ Icc (-Real.pi) (5 * Real.pi)) : timeBump t = 1 :=
  timeBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [timeBump] <;> linarith [ht.1, ht.2])

/-- The support of the bump function. -/
theorem tsupport_timeBump : tsupport timeBump ⊆ Ioo (-(2 * Real.pi)) (6 * Real.pi) := fun t ht => by
  have h := timeBump.tsupport_eq.subset ht
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h
  simp only [timeBump] at h
  constructor <;> linarith [h.1, h.2, Real.pi_pos]

/-- The support of a product of functions of two variables. -/
theorem tsupport_mul_subset {Y : Type*} [TopologicalSpace Y] (f : ℝ → ℝ) (f' : Y → ℝ) :
    tsupport (fun p : ℝ × Y => f p.1 * f' p.2) ⊆ tsupport f ×ˢ tsupport f' :=
  closure_minimal (fun _ hp => ⟨subset_tsupport f (left_ne_zero_of_mul hp), subset_tsupport f'
    (right_ne_zero_of_mul hp)⟩) ((isClosed_tsupport f).prod (isClosed_tsupport f'))

end FurtherProofs.InstantonKnot.Official
