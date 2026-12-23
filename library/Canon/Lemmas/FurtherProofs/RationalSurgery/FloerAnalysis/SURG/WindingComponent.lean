/-
The small triangles of a generator of the winding diagram and the discs confined to their bands.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The triangles beside a generator

A generator `σ` of the knot's diagram and a number `k ≤ a + b` of full turns give a triangle in
the strip over each band, between the radius of the generator, the winding family and the core:
under the translate, or cut off by the winding curve, long when `k` is far from `a`.  A disc in
such a band with the edges on the three families and the right vertices is that triangle, however
often it winds round the band.
-/

open scoped Topology Real
open Set Function Filter Metric

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

/-- The right half of the circle is connected. -/
theorem isPreconnected_rightArc : IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} := by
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

/-- The lower left quarter of the circle is connected. -/
theorem isPreconnected_lowerLeftArc :
    IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0} := by
  have h : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0} =
      (fun y : ℝ => (⟨-√(1 - y ^ 2), y⟩ : ℂ)) '' Icc (-1) 0 := by
    ext z
    constructor
    · rintro ⟨hn, hre, him⟩
      refine ⟨z.im, ⟨(abs_le.1 (hn ▸ Complex.abs_im_le_norm z)).1, him⟩, Complex.ext ?_ rfl⟩
      have := Complex.sq_norm z
      rw [hn, Complex.normSq_apply] at this
      show -√(1 - z.im ^ 2) = z.re
      rw [show 1 - z.im ^ 2 = (-z.re) ^ 2 by linarith, Real.sqrt_sq (neg_nonneg.2 hre), neg_neg]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, neg_nonpos.2 (Real.sqrt_nonneg _), hy.2⟩
      rw [Complex.norm_def, Complex.normSq_mk, neg_mul_neg,
        Real.mul_self_sqrt (by nlinarith [hy.1, hy.2]), show 1 - y ^ 2 + y * y = 1 by ring,
        Real.sqrt_one]
  rw [h]
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
