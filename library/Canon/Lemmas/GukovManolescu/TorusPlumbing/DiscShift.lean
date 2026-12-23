import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A translation of a disc, cut off

A smooth bijection of the plane with positive Jacobian determinant which moves the disc of radius
two by `-1` and is the identity far out.  It carries the core of a solid torus onto a parallel
circle, and is the step that splits a rational surgery coefficient.

## Main results

* `GukovManolescu.exists_discShift`
-/

open scoped ContDiff NNReal
open Metric

noncomputable section

namespace GukovManolescu

/-- The determinant of the identity minus the rank one map `v ↦ l v`, read as a real number, is
`1 - l 1`. -/
theorem det_one_sub_smulRight (l : ℂ →L[ℝ] ℝ) :
    LinearMap.det
        ((ContinuousLinearMap.id ℝ ℂ - Complex.ofRealCLM.comp l : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      1 - l 1 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

/-- A smooth bijection of the plane with positive Jacobian determinant that translates the disc
of radius two by `-1` and is the identity outside a disc. -/
theorem exists_discShift :
    ∃ (φ : ℂ → ℂ) (R : ℝ), ContDiff ℝ ∞ φ ∧ Function.Bijective φ ∧
      (∀ w, 0 < (fderiv ℝ φ w).det) ∧ (∀ w, ‖w‖ ≤ 2 → φ w = w - 1) ∧
      ∀ w, R ≤ ‖w‖ → φ w = w := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((b.contDiff (n := 1)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  set Λ : ℝ := max 2 (2 * C)
  have hΛ2 : 2 ≤ Λ := le_max_left _ _
  have hΛ : 0 < Λ := two_pos.trans_le hΛ2
  set f : ℂ → ℝ := fun w => b (Λ⁻¹ • w) with hf
  set d : ℂ → ℂ →L[ℝ] ℝ := fun w =>
    (fderiv ℝ b (Λ⁻¹ • w)).comp (Λ⁻¹ • ContinuousLinearMap.id ℝ ℂ) with hd
  have hfs : ContDiff ℝ ∞ f := b.contDiff.comp (contDiff_id.const_smul _)
  have hfd : ∀ w, HasFDerivAt f (d w) w := fun w =>
    HasFDerivAt.comp (g := ⇑b) (f := fun z : ℂ => Λ⁻¹ • z) w
      ((b.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
      ((hasFDerivAt_id w).const_smul Λ⁻¹)
  have hd2 : ∀ w, ‖d w‖ ≤ 1 / 2 := fun w => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have h1 : C * Λ⁻¹ ≤ 1 / 2 := by
      have h := le_max_right (2 : ℝ) (2 * C)
      rw [mul_inv_le_iff₀ hΛ]
      linarith
    refine le_trans ?_ h1
    refine mul_le_mul (hC _) ?_ (norm_nonneg _) h0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hΛ)]
    exact mul_le_of_le_one_right (inv_pos.2 hΛ).le ContinuousLinearMap.norm_id_le
  have hlip : ∀ w z, |f w - f z| ≤ 1 / 2 * ‖w - z‖ := fun w z =>
    (convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hfd x).hasFDerivWithinAt) (fun x _ => hd2 x) trivial trivial :)
  refine ⟨fun w => w - (f w : ℂ), 2 * Λ, contDiff_id.sub (Complex.ofRealCLM.contDiff.comp hfs),
    ⟨fun w z hwz => ?_, fun y => ?_⟩, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h1 : w - z = ((f w - f z : ℝ) : ℂ) := by push_cast; linear_combination hwz
    have h2 : ‖w - z‖ ≤ 1 / 2 * ‖w - z‖ := by
      refine le_trans (le_of_eq ?_) (hlip w z)
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have hc : ContractingWith (1 / 2) fun w : ℂ => y + (f w : ℂ) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w z => ?_⟩
      rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      exact (hlip w z).trans (le_of_eq (by norm_num))
    refine ⟨hc.fixedPoint _, ?_⟩
    have h := hc.fixedPoint_isFixedPt
    exact sub_eq_iff_eq_add.2 h.eq.symm
  · have h : HasFDerivAt (fun w => w - (f w : ℂ))
        (ContinuousLinearMap.id ℝ ℂ - Complex.ofRealCLM.comp (d w)) w :=
      (hasFDerivAt_id w).sub (Complex.ofRealCLM.hasFDerivAt.comp w (hfd w))
    rw [h.fderiv]
    change 0 < LinearMap.det _
    rw [det_one_sub_smulRight]
    have h2 := (d w).le_opNorm 1
    rw [norm_one, mul_one, Real.norm_eq_abs] at h2
    linarith [le_abs_self ((d w) 1), hd2 w]
  · have h : ‖Λ⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hΛ), inv_mul_le_iff₀ hΛ, mul_one]
      exact hw.trans hΛ2
    have h1 : f w = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)
    change w - (f w : ℂ) = _
    rw [h1, Complex.ofReal_one]
  · have h : (2 : ℝ) ≤ dist (Λ⁻¹ • w) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hΛ),
        le_inv_mul_iff₀ hΛ]
      linarith
    have h0 : f w = 0 := b.zero_of_le_dist h
    change w - (f w : ℂ) = _
    rw [h0, Complex.ofReal_zero, sub_zero]

end GukovManolescu

end
