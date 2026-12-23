/-
Profiles on the unit interval.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Profiles on the unit interval

Heights and positions along the unit interval are given by smooth functions with positive
derivative there.

## Main results

* `LatticeConjectures.Skein.strictMonoOn_of_deriv_pos_Icc`: such a function increases.
-/

open Set
open scoped ContDiff

namespace LatticeConjectures.Skein

/-- A smooth function with positive derivative on the unit interval increases there. -/
theorem strictMonoOn_of_deriv_pos_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv f x) : StrictMonoOn f (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuous.continuousOn fun x hx =>
    h x (interior_subset hx)

end LatticeConjectures.Skein
