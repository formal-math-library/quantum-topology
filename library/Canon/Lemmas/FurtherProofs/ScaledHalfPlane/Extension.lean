/-
Functions on the real line extended to the half plane with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Extension from the real line

A function of the real line is extended to the half plane, constant in vertical direction, and cut
off where the height is half the scale.  So bounds at the scale are kept.

## Main results

* `ScaledHalfPlane.exists_extension`: functions that are small at the scale extend to such ones.
-/

open Set Topology
open scoped ContDiff
open KnotContact (upperHalf)

namespace ScaledHalfPlane

variable {X : Finset ℂ} {z : ℂ}

/-- The quotient of the height and the scale has a bounded derivative at the scale. -/
theorem scale_mul_norm_fderiv_im_div_le (hX : X.Nonempty) (hz : z ∉ X)
    (h : |z.im| ≤ scale X z) : scale X z * ‖fderiv ℝ (fun z => z.im / scale X z) z‖ ≤ 2 := by
  have hs := scale_pos hX hz
  have h1 := ((hasDerivAt_inv hs.ne').comp_hasFDerivAt z
    ((contDiffAt_scale hX hz).differentiableAt (by simp)).hasFDerivAt)
  have h2 := (Complex.imCLM.hasFDerivAt (x := z)).mul h1
  have h3 : fderiv ℝ (fun z => z.im / scale X z) z = _ := h2.fderiv
  have h4 := norm_fderiv_scale_le hX hz
  rw [h3]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le).trans ?_
  simp only [norm_smul, Complex.imCLM_apply, Function.comp_apply, norm_neg, norm_inv, norm_pow,
    Real.norm_eq_abs, abs_of_pos hs, Complex.imCLM_norm]
  have h5 : |z.im| * ‖fderiv ℝ (scale X) z‖ ≤ scale X z * 1 :=
    mul_le_mul h h4 (norm_nonneg _) hs.le
  field_simp
  linarith

/-- **Extension from the real line.**  A function of the real line that is small at the scale, with
its derivative, extends to the half plane with this property. -/
theorem exists_extension : ∃ c : ℝ, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Finset ℂ} {O O' : Set ℂ} {m : ℝ → E} {η : ℝ}, X.Nonempty → IsOpen O →
    (∀ z ∈ (O' ∩ upperHalf) \ X, z.im ≤ scale X z / 2 → (z.re : ℂ) ∈ O) → 0 ≤ η →
    ContDiffOn ℝ ∞ m {s | (s : ℂ) ∈ O \ X} →
    (∀ s : ℝ, (s : ℂ) ∈ O \ X → ‖m s‖ ≤ η ∧ scale X s * ‖deriv m s‖ ≤ η) →
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g ((O' ∩ upperHalf) \ X) ∧ (∀ s : ℝ, g s = m s) ∧
      ∀ z ∈ (O' ∩ upperHalf) \ X, ‖g z‖ ≤ η ∧
        scale X z * ‖fderivWithin ℝ g upperHalf z‖ ≤ c * η := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    (b.contDiff.continuous_deriv (n := ∞) (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨2 * B + 2, fun {E} _ _ {X O O' m η} hX hO hOO' hη hm hb => ?_⟩
  let q (z : ℂ) : ℝ := z.im / scale X z
  let g (z : ℂ) : E := b (q z) • m z.re
  have key (z : ℂ) (hz : z ∈ (O' ∩ upperHalf) \ X) : ContDiffAt ℝ ∞ g z ∧ ‖g z‖ ≤ η ∧
      scale X z * ‖fderiv ℝ g z‖ ≤ (2 * B + 2) * η := by
    have hs := scale_pos hX (z := z) hz.2
    have him : 0 ≤ z.im := hz.1.2
    have hq : ContDiffAt ℝ ∞ q z :=
      Complex.imCLM.contDiff.contDiffAt.div (contDiffAt_scale hX hz.2) hs.ne'
    by_cases h : z.im ≤ scale X z / 2
    · have h2 : ‖z - z.re‖ = z.im := by
        rw [show z - z.re = z.im * Complex.I from Complex.ext (by simp) (by simp)]
        simpa using him
      have hre : (z.re : ℂ) ∈ O \ X := by
        refine ⟨hOO' z hz h, fun hX' => ?_⟩
        have h1 := scale_le (z := z) hX' fun h => hz.2 (h ▸ hX')
        linarith
      have hU : IsOpen {s : ℝ | (s : ℂ) ∈ O \ X} :=
        (hO.sdiff X.finite_toSet.isClosed).preimage Complex.continuous_ofReal
      have hm' : ContDiffAt ℝ ∞ m z.re := hm.contDiffAt (hU.mem_nhds hre)
      have h3 := (hm'.differentiableAt (by simp)).hasFDerivAt.comp z
        (Complex.reCLM.hasFDerivAt (x := z))
      have h4 := (b.contDiff.differentiable (n := ∞) (by simp) (q z)).hasDerivAt.comp_hasFDerivAt z
        (hq.differentiableAt (by simp)).hasFDerivAt
      have h5 := h4.smul h3
      obtain ⟨h6, h7⟩ := hb z.re hre
      refine ⟨(b.contDiff.contDiffAt.comp z hq).smul
        (hm'.comp z Complex.reCLM.contDiff.contDiffAt), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h6
      · have h8 : ‖(fderiv ℝ m z.re).comp Complex.reCLM‖ ≤ ‖deriv m z.re‖ := by
          rw [norm_deriv_eq_norm_fderiv]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq ?_
          rw [Complex.reCLM_norm, mul_one]
        have h9 := scale_mul_norm_fderiv_im_div_le hX hz.2 (by rw [abs_of_nonneg him]; linarith)
        have h10 := (abs_sub_le_iff.1 (abs_scale_sub_le hX hz.2 hre.2)).1
        have h11 := norm_nonneg (deriv m z.re)
        have h12 : fderiv ℝ g z = _ := h5.fderiv
        have h13 : ‖deriv b (q z)‖ * ‖fderiv ℝ q z‖ * ‖m z.re‖ ≤ B * ‖fderiv ℝ q z‖ * η := by
          gcongr
          exact hB _
        have h14 : ‖(b ∘ q) z‖ * ‖(fderiv ℝ m z.re).comp Complex.reCLM‖ ≤ 1 * ‖deriv m z.re‖ := by
          gcongr
          rw [Function.comp_apply, Real.norm_of_nonneg b.nonneg]
          exact b.le_one
        rw [h12]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul]
        have h15 : scale X z * ‖deriv m z.re‖ ≤ 2 * scale X z.re * ‖deriv m z.re‖ := by
          gcongr
          linarith
        have h16 : B * η * (scale X z * ‖fderiv ℝ q z‖) ≤ B * η * 2 := by
          gcongr
        have h17 := mul_le_mul_of_nonneg_left h13 hs.le
        have h18 := mul_le_mul_of_nonneg_left h14 hs.le
        simp only [Function.comp_apply] at h18 ⊢
        nlinarith
    · have h0 : g =ᶠ[𝓝 z] 0 := by
        have h1 : ∀ᶠ w in 𝓝 z, 1 / 2 < q w := hq.continuousAt.eventually
          (lt_mem_nhds (by rw [lt_div_iff₀ hs]; linarith))
        filter_upwards [h1] with w hw
        have : b (q w) = 0 := b.zero_of_le_dist (by
          rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact hw.le)
        simp [g, this]
      refine ⟨contDiffAt_const.congr_of_eventuallyEq h0, ?_, ?_⟩
      · rwa [h0.self_of_nhds, Pi.zero_apply, norm_zero]
      · rw [h0.fderiv_eq, Pi.zero_def, fderiv_const_apply, norm_zero, mul_zero]
        positivity
  refine ⟨g, fun z hz => (key z hz).1.contDiffWithinAt, fun s => ?_,
    fun z hz => ⟨(key z hz).2.1, ?_⟩⟩
  · have : b (q s) = 1 := b.one_of_mem_closedBall (by simp [q, b])
    simp [g, this]
  · rw [fderivWithin_eq_fderiv (uniqueDiffOn_upperHalf z hz.1.2)
      ((key z hz).1.differentiableAt (by simp))]
    exact (key z hz).2.2

end ScaledHalfPlane
