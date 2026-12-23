/-
Holomorphic functions on the half plane that are real on the boundary and grow slowly.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Solution
import Canon.Lemmas.Analysis.Complex.HalfPlaneReflection
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The kernel on the half plane

A solution of `∂u/∂x + i ∂u/∂y = 0` on the closed half plane that is real on the boundary continues
to the plane by reflection, so by Liouville it is constant if it grows more slowly than `|z|` and
affine if it grows more slowly than `|z| ^ 2`.

## Main statements

* `KnotContact.eq_affine_of_equation`, `KnotContact.eq_const_of_equation`.
-/

open Set Metric Filter
open scoped Topology ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact

variable {E : ℂ → ℂ} {γ C : ℝ}

theorem eq_zero_of_norm_le (hE : Differentiable ℂ E)
    (hb : ∀ z, ‖E z‖ ≤ C * (1 + ‖z‖) ^ γ) (hγ : γ < 0) (z : ℂ) : E z = 0 := by
  refine hE.apply_eq_of_tendsto_cocompact z ?_
  refine squeeze_zero_norm hb ?_
  have : Tendsto (fun x : ℂ => (1 + ‖x‖) ^ γ) (cocompact ℂ) (𝓝 0) := by
    rw [show γ = -(-γ) by ring]
    exact (tendsto_rpow_neg_atTop (neg_pos.2 hγ)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop)
  simpa using this.const_mul C

theorem exists_norm_dslope_le (hE : Differentiable ℂ E)
    (hb : ∀ z, ‖E z‖ ≤ C * (1 + ‖z‖) ^ γ) (hγ : 0 ≤ γ) :
    ∃ C', ∀ z, ‖dslope E 0 z‖ ≤ C' * (1 + ‖z‖) ^ (γ - 1) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  have hd : Differentiable ℂ (dslope E 0) := fun z =>
    ((Complex.differentiableOn_dslope univ_mem).2 hE.differentiableOn).differentiableAt univ_mem
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    ((hd.continuous.norm.div (Continuous.rpow_const (f := fun z : ℂ => 1 + ‖z‖) (p := γ - 1)
      (by fun_prop) fun z => Or.inl (by positivity)) fun z => by positivity).continuousOn)).bddAbove
  refine ⟨max M (4 * C), fun z => ?_⟩
  rw [← div_le_iff₀ (by positivity)]
  rcases le_or_gt ‖z‖ 1 with h | h
  · exact le_max_of_le_left (hM ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩)
  · have hz : z ≠ 0 := fun e => by simp [e] at h; linarith
    refine le_max_of_le_right ?_
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, norm_div,
      Real.rpow_sub_one (by positivity), div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
      div_le_iff₀ (by positivity)]
    have h0 := hb 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h0
    have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ γ := Real.one_le_rpow (by linarith) hγ
    have h2 : ‖E z - E 0‖ ≤ 2 * (C * (1 + ‖z‖) ^ γ) :=
      (norm_sub_le _ _).trans (by nlinarith [hb z])
    nlinarith [mul_le_mul h2 (show 1 + ‖z‖ ≤ 2 * ‖z‖ by linarith) (by positivity) (by positivity)]

theorem eq_const_of_norm_le (hE : Differentiable ℂ E)
    (hb : ∀ z, ‖E z‖ ≤ C * (1 + ‖z‖) ^ γ) (hγ0 : 0 ≤ γ) (hγ : γ < 1) (z : ℂ) : E z = E 0 := by
  obtain ⟨C', hC'⟩ := exists_norm_dslope_le hE hb hγ0
  have hd : Differentiable ℂ (dslope E 0) := fun z =>
    ((Complex.differentiableOn_dslope univ_mem).2 hE.differentiableOn).differentiableAt univ_mem
  have := sub_smul_dslope E 0 z
  rw [eq_zero_of_norm_le hd hC' (by linarith) z, smul_zero] at this
  exact sub_eq_zero.1 this.symm

theorem eq_affine_of_norm_le (hE : Differentiable ℂ E)
    (hb : ∀ z, ‖E z‖ ≤ C * (1 + ‖z‖) ^ γ) (hγ0 : 1 ≤ γ) (hγ : γ < 2) (z : ℂ) :
    E z = E 0 + z * (E 1 - E 0) := by
  obtain ⟨C', hC'⟩ := exists_norm_dslope_le hE hb (by linarith)
  have hd : Differentiable ℂ (dslope E 0) := fun z =>
    ((Complex.differentiableOn_dslope univ_mem).2 hE.differentiableOn).differentiableAt univ_mem
  have hc : ∀ z, dslope E 0 z = dslope E 0 0 :=
    eq_const_of_norm_le hd hC' (by linarith) (by linarith)
  have h1 := sub_smul_dslope E 0 1
  have h2 := sub_smul_dslope E 0 z
  rw [hc] at h1 h2
  simp only [sub_zero, smul_eq_mul] at h1 h2
  rw [← h1]
  linear_combination -h2

variable {η : ℂ → ℂ}

/-- A solution that is real on the boundary extends to an entire function with the same bound. -/
theorem exists_entire_extension (hc : ContinuousOn η upperHalf)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ η z ∧
      fderiv ℝ η z 1 + I * fderiv ℝ η z I = 0)
    (hr : ∀ s : ℝ, (η s).im = 0) (hb : ∀ z ∈ upperHalf, ‖η z‖ ≤ C * (1 + ‖z‖) ^ γ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ EqOn F η upperHalf ∧
      ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ γ := by
  obtain ⟨F, hF, hFη, hsym⟩ := Complex.exists_differentiableOn_eqOn_conj_symm (U := univ) (f := η)
    isOpen_univ (fun _ _ => trivial) (by rw [univ_inter]; exact hc)
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hd z hz.2
      refine (differentiableAt_complex_iff_differentiableAt_real.2
        ⟨h1, ?_⟩).differentiableWithinAt
      rw [smul_eq_mul]
      linear_combination (-I) * h2 + (fderiv ℝ η z I) * Complex.I_mul_I)
    (fun z _ hz => by
      have : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz])
      rw [← this]
      exact hr _)
  refine ⟨F, fun z => hF.differentiableAt univ_mem, fun z hz => hFη ⟨trivial, hz⟩, fun z => ?_⟩
  rcases le_total 0 z.im with h | h
  · rw [hFη ⟨trivial, h⟩]
    exact hb z h
  · have h' : conj z ∈ upperHalf := by simpa [upperHalf] using h
    have := hb _ h'
    rw [← hFη ⟨trivial, h'⟩, hsym z trivial, Complex.norm_conj, Complex.norm_conj] at this
    exact this

/-- A slowly growing solution that is real on the boundary is constant. -/
theorem eq_const_of_equation (hc : ContinuousOn η upperHalf)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ η z ∧
      fderiv ℝ η z 1 + I * fderiv ℝ η z I = 0)
    (hr : ∀ s : ℝ, (η s).im = 0) (hb : ∀ z ∈ upperHalf, ‖η z‖ ≤ C * (1 + ‖z‖) ^ γ)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1) {z : ℂ} (hz : z ∈ upperHalf) : η z = η 0 := by
  obtain ⟨F, hF, hFη, hFb⟩ := exists_entire_extension hc hd hr hb
  rw [← hFη hz, ← hFη (show (0 : ℂ) ∈ upperHalf by simp [upperHalf])]
  exact eq_const_of_norm_le hF hFb hγ0 hγ z

/-- A solution that is real on the boundary and grows more slowly than `|z| ^ 2` is affine. -/
theorem eq_affine_of_equation (hc : ContinuousOn η upperHalf)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ η z ∧
      fderiv ℝ η z 1 + I * fderiv ℝ η z I = 0)
    (hr : ∀ s : ℝ, (η s).im = 0) (hb : ∀ z ∈ upperHalf, ‖η z‖ ≤ C * (1 + ‖z‖) ^ γ)
    (hγ0 : 1 ≤ γ) (hγ : γ < 2) {z : ℂ} (hz : z ∈ upperHalf) :
    η z = η 0 + z * (η 1 - η 0) := by
  obtain ⟨F, hF, hFη, hFb⟩ := exists_entire_extension hc hd hr hb
  rw [← hFη hz, ← hFη (show (0 : ℂ) ∈ upperHalf by simp [upperHalf]),
    ← hFη (show (1 : ℂ) ∈ upperHalf by simp [upperHalf])]
  exact eq_affine_of_norm_le hF hFb hγ0 hγ z

end KnotContact

end
