/-
Holomorphic functions on the half plane whose boundary values turn like a closing path.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Winding
import Canon.Lemmas.KnotContact.SourceCapping
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedEnd

/-!
# Turning functions

For every number `κ` there is a holomorphic function without zeros on the half plane, smooth up to
the boundary, whose argument there turns by `-κ π`, against the lines of a closing path.  At
infinity it is of the size of `|z| ^ κ`.  Multiplication by it turns solutions with the turning
boundary condition into solutions that are real on the boundary.

## Main definition

* `KnotContact.planeDbar u`: the operator `∂u/∂x + i ∂u/∂y`.

## Main results

* `KnotContact.exists_turning`: turning functions.
-/

open Set Filter Topology
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

/-- Angles on the line that are constant far out extend to the half plane; far out the extension is
linear in the argument. -/
theorem exists_extendedAngle {a : ℝ → ℝ} {p q R : ℝ} (ha : ContDiff ℝ ∞ a)
    (h0 : ∀ s ≥ R, a s = p) (h1 : ∀ s ≤ -R, a s = q) :
    ∃ A : ℂ → ℝ, ContDiffOn ℝ ∞ A upperHalf ∧ (∀ s : ℝ, A s = a s) ∧
      ∃ R' : ℝ, ∀ z ∈ upperHalf, R' ≤ ‖z‖ → A z = p + z.arg / Real.pi * (q - p) := by
  have hreal (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  set α : ℂ → ℝ := fun z => p + (cutLog z).im / Real.pi * (q - p)
  have hα : ContDiffOn ℝ ∞ α upperHalf := contDiffOn_const.add
    (((Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_cutLog).div_const _).mul
      contDiffOn_const)
  have hα' : ContDiff ℝ ∞ fun z : ℂ => α (z.re : ℝ) :=
    hα.comp_contDiff (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff) fun z => hreal _
  refine ⟨fun z => α z + Real.smoothTransition (1 - z.im) * (a z.re - α (z.re : ℝ)),
    hα.add (((Real.smoothTransition.contDiff.comp (contDiff_const.sub
      Complex.imCLM.contDiff)).mul ((ha.comp Complex.reCLM.contDiff).sub hα')).contDiffOn),
    fun s => ?_, max R 2 + 1, fun z hz hR => ?_⟩
  · simp
  · have hz0 := Complex.norm_le_abs_re_add_abs_im z
    have h2 : 2 ≤ ‖z‖ := by linarith [le_max_right R 2]
    have h3 : Real.smoothTransition (1 - z.im) * (a z.re - α (z.re : ℝ)) = 0 := by
      obtain h | h := le_total (max R 2) |z.re|
      · obtain h' | h' := le_total 0 z.re
        · rw [abs_of_nonneg h'] at h
          simp only [α]
          rw [h0 _ ((le_max_left _ _).trans h), cutLog_im_pos ((le_max_right _ _).trans h)]
          simp
        · rw [abs_of_nonpos h'] at h
          simp only [α]
          rw [h1 _ (by linarith [le_max_left R 2]), cutLog_im_neg (by linarith [le_max_right R 2])]
          simp [Real.pi_ne_zero]
      · rw [abs_of_nonneg (a := z.im) hz] at hz0
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    have h4 : (cutLog z).im = z.arg := by
      rw [cutLog_of_two_le h2, halfLog_im hz (by
        rintro rfl
        norm_num at h2)]
    simp only [h3, add_zero, α, h4]

/-- The Cauchy-Riemann operator of a function on the half plane. -/
def planeDbar (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderivWithin ℝ u upperHalf z 1 + I * fderivWithin ℝ u upperHalf z I

/-- **A holomorphic function without zeros** on the half plane whose argument on the boundary turns
by `-κ π`. -/
theorem exists_turning (κ : ℝ) : ∃ (g : ℂ → ℂ) (C : ℝ), ContDiffOn ℝ ∞ g upperHalf ∧
    (∀ z, g z ≠ 0) ∧ (∀ z ∈ upperHalf, planeDbar g z = 0) ∧
      (∀ s : ℝ, (g s * Complex.exp (κ * Real.pi * closingTime s * I)).im = 0) ∧
        ∀ z ∈ upperHalf, ‖g z‖ ≤ C * (1 + ‖z‖) ^ κ := by
  have ht : ContDiff ℝ ∞ closingTime := Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)
  obtain ⟨A, hA, hAs, R, hAR⟩ := exists_extendedAngle (p := 1) (q := 0) (R := 1) ht
    (fun s hs => Real.smoothTransition.one_of_one_le (by linarith))
    fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  set h : ℂ → ℂ := fun z => ((κ * (cutLog z).re : ℝ) : ℂ) - (κ * Real.pi * A z : ℝ) * I
  have hh : ContDiffOn ℝ ∞ h upperHalf :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul
      (Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_cutLog))).sub
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hA)).mul contDiffOn_const)
  have hfar {z : ℂ} (hz : z ∈ upperHalf) (hR : max R 3 < ‖z‖) : planeDbar h z = 0 := by
    have h1 {w : ℂ} (hw : w ∈ upperHalf) (hR : max R 3 < ‖w‖) :
        h w = κ * cutLog w + -(κ * Real.pi * I) := by
      have h2 : (cutLog w).im = w.arg := by
        rw [cutLog_of_two_le (by linarith [le_max_right R 3]), halfLog_im hw
          (norm_pos_iff.1 (by linarith [le_max_right R 3]))]
      have h3 : A w = 1 - (cutLog w).im / Real.pi := by
        rw [hAR w hw ((le_max_left _ _).trans hR.le), h2]
        ring
      have h4 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      simp only [h, h3]
      conv_rhs => rw [← Complex.re_add_im (cutLog w)]
      push_cast
      field_simp
      ring
    have h2 : h =ᶠ[𝓝[upperHalf] z] fun w => κ * cutLog w + -(κ * Real.pi * I) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hR)] with w hw hw' using h1 hw hw'
    have h3 := ((contDiffOn_cutLog z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [planeDbar, h2.fderivWithin_eq (h1 hz hR), ((h3.const_mul (κ : ℂ)).add_const
      (-(κ * Real.pi * I))).fderivWithin (uniqueDiffOn_upperHalf z hz)]
    refine Eq.trans ?_ ((congrArg Neg.neg (windingPotential_far κ hz
      ((le_max_right R 3).trans hR.le))).trans neg_zero)
    simp only [windingPotential, smul_apply, smul_eq_mul]
    ring
  have hq : ContDiffOn ℝ ∞ (fun z => -planeDbar h z) upperHalf := by
    have h1 (v : ℂ) : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ h upperHalf z v) upperHalf :=
      (hh.fderivWithin uniqueDiffOn_upperHalf (by simp)).clm_apply contDiffOn_const
    exact ((h1 1).add (contDiffOn_const.mul (h1 I))).neg
  obtain ⟨η, hη, hηr, hηq, hηb⟩ := exists_real_solution 0 le_rfl one_lt_two hq fun n => by
    have h1 : IsExpBound n (-2) fun w => -planeDbar h (Complex.exp w) :=
      ((isExpBound_exp (-2) n).const_mul 0).congr_far (R := Real.log (max R 3) + 1)
        ((hq.of_le (by exact_mod_cast le_top)).comp (Complex.contDiff_exp (𝕜 := ℝ)
          (n := n)).contDiffOn mapsTo_exp_upperHalf) fun w hw hR => by
            rw [hfar (mapsTo_exp_upperHalf hw), neg_zero, zero_mul]
            rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp (by positivity)]
            linarith
    exact ⟨1, one_pos, h1.mono le_rfl (by norm_num)⟩
  obtain ⟨δ, hδ, hηb⟩ := hηb 0
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_expBound hη.continuousOn
    (hηb.mono (γ' := 0) le_rfl (by simpa using hδ.le))
  obtain ⟨C', hC0, hC'⟩ := exists_norm_le_of_expBound (contDiffOn_winding κ).continuousOn
    (isExpBound_winding κ 0)
  simp only [Real.rpow_zero, mul_one] at hC
  refine ⟨fun z => Complex.exp (h z + η z), Real.exp C * C', (hh.add hη).cexp,
    fun z => Complex.exp_ne_zero _, fun z hz => ?_, fun s => ?_, fun z hz => ?_⟩
  · have h1 := ((hh z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 := ((hη z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h3 := hηq z hz
    rw [planeDbar] at h3 ⊢
    rw [(h1.fun_add h2).cexp.fderivWithin (uniqueDiffOn_upperHalf z hz)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination Complex.exp (h z + η z) * h3
  · have h1 : ((η s).re : ℂ) = η s := Complex.ext rfl (hηr s).symm
    have h2 : h s + η s + κ * Real.pi * closingTime s * I =
        (κ * (cutLog s).re + (η s).re : ℝ) := by
      simp only [h, hAs]
      push_cast
      rw [h1]
      ring
    rw [← Complex.exp_add, h2, ← Complex.ofReal_exp, Complex.ofReal_im]
  · have h1 := hC' z hz
    rw [winding, Complex.norm_exp, Complex.re_ofReal_mul] at h1
    have h2 : (h z).re = κ * (cutLog z).re := by simp [h]
    rw [Complex.norm_exp, Complex.add_re, h2, add_comm, Real.exp_add, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans
      ((Complex.abs_re_le_norm _).trans (hC z hz)))) h1 (Real.exp_pos _).le (Real.exp_pos _).le

end KnotContact

end
