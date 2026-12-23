/-
Lemmas of `WindingComponent`, with lighter imports.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The triangles beside a generator

The lemmas of `FloerAnalysis.SURG.WindingComponent` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Surgery.isPreconnected_rightArc'`
-/

open scoped Topology Real

open Set Function Filter Metric

noncomputable section

namespace FloerAnalysis.Surgery

/-- The right half of the circle is connected. -/
theorem isPreconnected_rightArc' : IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} := by
  have h : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} =
      (fun y : ℝ => (⟨√(1 - y ^ 2), y⟩ : ℂ)) '' Icc (-1) 1 := by
    ext z
    constructor
    · rintro ⟨hn, hre⟩
      refine ⟨z.im, abs_le.1 (hn ▸ Complex.abs_im_le_norm z), Complex.ext ?_ rfl⟩
      have := Complex.sq_norm z
      rw [hn, Complex.normSq_apply] at this
      show √(1 - z.im ^ 2) = z.re
      rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq hre]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, Real.sqrt_nonneg _⟩
      rw [Complex.norm_def, Complex.normSq_mk,
        Real.mul_self_sqrt (by nlinarith [hy.1, hy.2]), show 1 - y ^ 2 + y * y = 1 by ring,
        Real.sqrt_one]
  rw [h]
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

end FloerAnalysis.Surgery
