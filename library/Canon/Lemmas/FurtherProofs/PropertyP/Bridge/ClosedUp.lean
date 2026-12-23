/-
The closed surface of a handle lies in the box of the handle, and is regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CapHeight

/-!
# The closed surface of a handle

The annulus with a handle is closed by an annulus.  The surfaces near the closed one fill a compact
part of the box of the handle, and zero is a regular value of their function.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

theorem isOpen_handleBox : IsOpen handleBox := by
  have h1 : IsOpen {y : ℂ × ℝ | y.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have h2 : ContinuousOn (fun y : ℂ × ℝ => |Real.log ‖y.1‖|) {y | y.1 ≠ 0} :=
    (continuous_fst.norm.continuousOn.log fun y hy => norm_ne_zero_iff.2 hy).abs
  convert (h2.isOpen_inter_preimage h1 (isOpen_Iio (a := 4))).inter
    (isOpen_lt (f := fun y : ℂ × ℝ => |y.2|) (g := fun _ => 4) (by fun_prop) continuous_const)
    using 1
  ext y
  simp [handleBox, and_assoc]

namespace IsHandle

variable {Φ : ℂ × ℝ → ℝ}

theorem contDiffOn_closedUp (hΦ : IsHandle Φ) : ContDiffOn ℝ ∞ (closedUp Φ) {y | y.1 ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun y : ℂ × ℝ => (y.2, Real.log ‖y.1‖)) {y | y.1 ≠ 0} :=
    contDiffOn_snd.prodMk ((contDiffOn_fst.norm ℝ fun y hy => hy).log fun y hy =>
      norm_ne_zero_iff.2 hy)
  exact (contDiff_capHeight.comp_contDiffOn h1).add (hΦ.contDiffOn.sub contDiffOn_snd)

/-- The surfaces near the closed one lie in the box. -/
theorem lt_of_le_closedUp (hΦ : IsHandle Φ) {y : ℂ × ℝ} (h0 : y.1 ≠ 0)
    (h : -(1 / 8) ≤ closedUp Φ y) : |Real.log ‖y.1‖| < 7 / 2 ∧ |y.2| < 3 := by
  by_cases h1 : 1 ≤ |Real.log ‖y.1‖| ∨ 1 / 2 ≤ |y.2|
  · rw [closedUp, hΦ.apply_eq h0 h1, sub_self, add_zero] at h
    obtain ⟨h2, h3, h4⟩ := lt_of_le_capHeight h
    exact ⟨h4, abs_lt.2 ⟨by linarith, h3⟩⟩
  · push Not at h1
    exact ⟨h1.1.trans (by norm_num), h1.2.trans (by norm_num)⟩

/-- Zero is a regular value. -/
theorem fderiv_closedUp_ne_zero (hΦ : IsHandle Φ) {y : ℂ × ℝ} (h0 : y.1 ≠ 0)
    (h : closedUp Φ y = 0) : fderiv ℝ (closedUp Φ) y ≠ 0 := by
  have hlog : ContinuousAt (fun y : ℂ × ℝ => |Real.log ‖y.1‖|) y :=
    (continuousAt_fst.norm.log (norm_ne_zero_iff.2 h0)).abs
  by_cases h2 : y.2 < 1 ∧ |Real.log ‖y.1‖| < 2
  · have h3 : closedUp Φ =ᶠ[𝓝 y] Φ := by
      filter_upwards [continuousAt_snd.eventually_lt continuousAt_const h2.1,
        hlog.eventually_lt continuousAt_const h2.2] with y' h3 h4
      rw [closedUp, capHeight_eq (a := (y'.2, Real.log ‖y'.1‖)) h3.le h4.le, add_sub_cancel]
    rw [h3.fderiv_eq]
    exact hΦ.fderiv_ne_zero h0 (h3.eq_of_nhds ▸ h)
  · intro h3
    let c (a : ℝ × ℝ) : ℂ × ℝ := (Real.exp a.2 • (y.1 / ‖y.1‖), a.1)
    have hc0 : c (y.2, Real.log ‖y.1‖) = y := by
      refine Prod.ext ?_ rfl
      simp only [c, Real.exp_log (norm_pos_iff.2 h0), Complex.real_smul]
      exact mul_div_cancel₀ _ (by simpa using h0)
    have hc : DifferentiableAt ℝ c (y.2, Real.log ‖y.1‖) := by
      simp only [c]
      fun_prop
    have hcn : ∀ a, ‖(c a).1‖ = Real.exp a.2 := fun a => by
      simp [c, h0]
    have h4 : ∀ᶠ a in 𝓝 (y.2, Real.log ‖y.1‖), closedUp Φ (c a) = capHeight a := by
      have h5 : ∀ᶠ a : ℝ × ℝ in 𝓝 (y.2, Real.log ‖y.1‖), 1 ≤ |a.2| ∨ 1 / 2 ≤ |a.1| := by
        rw [not_and_or, not_lt, not_lt] at h2
        rcases h2 with h2 | h2
        · filter_upwards [continuousAt_fst.abs.eventually_const_lt (u := 1 / 2)
            (show 1 / 2 < |y.2| by linarith [le_abs_self y.2])] with a ha
          exact .inr ha.le
        · filter_upwards [continuousAt_snd.abs.eventually_const_lt (u := 1)
            (show 1 < |Real.log ‖y.1‖| by linarith)] with a ha
          exact .inl ha.le
      filter_upwards [h5] with a ha
      have h6 : (c a).1 ≠ 0 := norm_ne_zero_iff.1 (hcn a ▸ (Real.exp_pos _).ne')
      rw [closedUp, hΦ.apply_eq h6 (by rwa [hcn, Real.log_exp]), sub_self, add_zero, hcn,
        Real.log_exp]
    refine fderiv_capHeight_ne_zero (a := (y.2, Real.log ‖y.1‖)) ?_ ?_
    · rw [← h4.self_of_nhds, hc0, h]
    · have h5 : DifferentiableAt ℝ (closedUp Φ) (c (y.2, Real.log ‖y.1‖)) := by
        rw [hc0]
        exact (hΦ.contDiffOn_closedUp.contDiffAt ((isOpen_ne_fun continuous_fst
          continuous_const).mem_nhds h0)).differentiableAt (by simp)
      have h6 := fderiv_comp (y.2, Real.log ‖y.1‖) h5 hc
      rw [hc0, h3, ContinuousLinearMap.zero_comp] at h6
      rw [← h6]
      exact (Filter.EventuallyEq.fderiv_eq h4).symm

/-- The surfaces near the closed one fill a compact part of the box. -/
theorem isCompact_closedUp (hΦ : IsHandle Φ) :
    IsCompact {y | y.1 ≠ 0 ∧ |closedUp Φ y| ≤ 1 / 8} := by
  let B : Set (ℂ × ℝ) := {ζ | ‖ζ‖ ∈ Icc (Real.exp (-(7 / 2))) (Real.exp (7 / 2))} ×ˢ Icc (-3) 3
  have hB0 : B ⊆ {y | y.1 ≠ 0} := fun y hy =>
    norm_pos_iff.1 ((Real.exp_pos _).trans_le hy.1.1)
  have hB : IsCompact B := by
    refine ((isCompact_closedBall (0 : ℂ) (Real.exp (7 / 2))).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun ζ hζ => ?_).prod isCompact_Icc
    exact mem_closedBall_zero_iff.2 hζ.2
  have h1 : {y | y.1 ≠ 0 ∧ |closedUp Φ y| ≤ 1 / 8} =
      B ∩ closedUp Φ ⁻¹' Icc (-(1 / 8)) (1 / 8) := by
    ext y
    refine ⟨fun h => ?_, fun h => ⟨hB0 h.1, abs_le.2 h.2⟩⟩
    obtain ⟨h2, h3⟩ := hΦ.lt_of_le_closedUp h.1 (abs_le.1 h.2).1
    have h4 := abs_le.1 h2.le
    rw [Real.le_log_iff_exp_le (norm_pos_iff.2 h.1), Real.log_le_iff_le_exp
      (norm_pos_iff.2 h.1)] at h4
    exact ⟨⟨h4, abs_le.1 h3.le⟩, abs_le.1 h.2⟩
  rw [h1]
  exact hB.of_isClosed_subset ((hΦ.contDiffOn_closedUp.continuousOn.mono
    hB0).preimage_isClosed_of_isClosed hB.isClosed isClosed_Icc) inter_subset_left

end IsHandle

end FurtherProofs.PropertyP
