/-
Flat connections on a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Perturbation

/-!
# Flat connections on a sheet

The frame of a flat connection on a sheet is parallel in all directions and its holonomies do not
depend on the time.

## Main results

* `FurtherProofs.PropertyP.IsSheetFrame.isFrameAlong_id`: the frame.
* `FurtherProofs.PropertyP.IsSheetFrame.fst_eq`, `snd_eq`: the holonomies.
-/

open scoped ContDiff Quaternion Topology
open Set FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {q : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]} {U V : ℝ → ℍ[ℝ]}
  {T : ℍ[ℝ]}

/-- **The frame of a flat connection** is parallel in all directions. -/
theorem IsSheetFrame.isFrameAlong_id (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T)
    (hflat : ∀ x ∈ cross, ∀ v w, formCurvature α x v w = 0) :
    IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) α cross g := by
  refine ⟨hg.isFrameAlong.contDiffOn, hg.isFrameAlong.norm_eq_one, fun x v hx => ?_⟩
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one _ hx])
  have hα' := hα.isConnectionOn.mono cross_subset_sheet
  have hpt : ∀ τ : ℝ, (x.1, sheetCenter) + τ • slice (x.2 - sheetCenter) =
      x - (1 - τ) • slice (x.2 - sheetCenter) := fun τ => by
    ext1
    · simp
    · simp only [slice_apply, Prod.smul_mk, Prod.snd_add, Prod.snd_sub, sub_smul, one_smul]
      abel
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ =>
      gaugeForm g α ((x.1, sheetCenter) + τ • slice (x.2 - sheetCenter)) (1, 0)) 0 τ :=
    fun τ hτ => by
      have hy := cross_starShaped x hx τ hτ
      rw [← hpt] at hy
      have h2 := hg.isFrameAlong.hasDerivAt_gaugeForm hα' isOpen_cross hy (1, 0)
      rwa [hflat _ hy, mul_zero, zero_mul] at h2
  have h2 := constant_of_has_deriv_right_zero
    (fun τ hτ => (h1 τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (h1 τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  have h3 : gaugeForm g α (x.1, sheetCenter) (1, 0) = 0 := by
    rw [gaugeForm_apply, hg.fderiv_center, mul_neg, mul_assoc, add_neg_cancel]
  simp only [hpt, sub_self, zero_smul, sub_zero] at h2
  rw [add_zero, h3, gaugeForm_apply, mul_assoc, ← mul_add, mul_eq_zero] at h2
  have h4 : fderiv ℝ g x (1, 0) = -(α x (1, 0) * g x) :=
    (neg_eq_of_add_eq_zero_right (h2.resolve_left (inv_ne_zero hg0))).symm
  have h5 : v = v.1 • ((1 : ℝ), (0 : ℂ)) + slice v.2 := by ext1 <;> simp
  rw [ContinuousLinearMap.id_apply, h5, map_add, map_smul, h4, hg.isFrameAlong.fderiv_eq x _ hx,
    map_add, map_smul, add_mul, smul_mul_assoc, smul_neg, neg_add]

/-- The holonomies of a flat connection do not depend on the time. -/
theorem IsSheetFrame.fst_eq (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T)
    (hflat : ∀ x ∈ cross, ∀ v w, formCurvature α x v w = 0) (t : ℝ) : U t = U 0 := by
  have h : ∀ t, HasDerivAt U 0 t := fun t => by
    have hseg : ∀ τ : ℝ, (t, sheetCenter) + τ • slice 1 ∈ cross := fun τ => Or.inl (by
      norm_num [horizontal, sheetCenter])
    simpa using hg.hasDerivAt_holonomy hα (W := horizontal) (v := 1) (p := q 1)
      (norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 1])) hα.add_one hg.add_one center_mem_horizontal
      (fun τ _ => hseg τ) (continuous_const (y := (0 : ℝ))) (w := 0)
      fun τ _ => by rw [hflat _ (hseg τ), mul_zero, zero_mul, smul_zero]
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

theorem IsSheetFrame.snd_eq (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T)
    (hflat : ∀ x ∈ cross, ∀ v w, formCurvature α x v w = 0) (t : ℝ) : V t = V 0 := by
  have h : ∀ t, HasDerivAt V 0 t := fun t => by
    have hseg : ∀ τ : ℝ, (t, sheetCenter) + τ • slice Complex.I ∈ cross := fun τ => Or.inr (by
      norm_num [vertical, sheetCenter])
    simpa using hg.hasDerivAt_holonomy hα (W := vertical) (v := Complex.I) (p := q 2)
      (norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 2])) hα.add_I hg.add_I center_mem_vertical
      (fun τ _ => hseg τ) (continuous_const (y := (0 : ℝ))) (w := 0)
      fun τ _ => by rw [hflat _ (hseg τ), mul_zero, zero_mul, smul_zero]
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

/-- A connection is flat at a point of the sheet if its curvature vanishes on the basis. -/
theorem formCurvature_eq_zero_of_basis {x : ℝ × ℂ}
    (h0 : ∀ s s', formCurvature α x (slice s) (slice s') = 0)
    (h1 : formCurvature α x (slice 1) (1, 0) = 0)
    (h2 : formCurvature α x (slice Complex.I) (1, 0) = 0) (v w : ℝ × ℂ) :
    formCurvature α x v w = 0 := by
  have hv : ∀ v : ℝ × ℂ, v = v.1 • ((1 : ℝ), (0 : ℂ)) + slice v.2 := fun v => by ext1 <;> simp
  have hs : ∀ s : ℂ, slice s = s.re • slice 1 + s.im • slice Complex.I := fun s => by
    ext1
    · simp
    · simp [Complex.re_add_im]
  have h3 : ∀ s, formCurvature α x (slice s) (1, 0) = 0 := fun s => by
    rw [hs, formCurvature_add_left, formCurvature_smul_left, formCurvature_smul_left, h1, h2,
      smul_zero, smul_zero, add_zero]
  have h4 : ∀ v : ℝ × ℂ, formCurvature α x v (1, 0) = 0 := fun v => by
    rw [hv v, formCurvature_add_left, h3, add_zero]
    simpa using formCurvature_smul_smul α x ((1 : ℝ), (0 : ℂ)) v.1 1
  have h5 : ∀ (v : ℝ × ℂ) (s : ℂ), formCurvature α x v (slice s) = 0 := fun v s => by
    rw [hv v, formCurvature_add_left, formCurvature_smul_left, formCurvature_swap, h3, h0, neg_zero,
      smul_zero, add_zero]
  rw [hv w, formCurvature_swap, formCurvature_add_left, formCurvature_smul_left,
    formCurvature_swap α x v, h4, formCurvature_swap α x v, h5, neg_zero, smul_zero, add_zero,
    neg_zero]

/-- **A critical point with real holonomies is flat** on a fundamental domain. -/
theorem IsCriticalSheet.formCurvature_eq_zero {κ : Fin 2 → ℝ → ℝ → ℝ} (hα : IsSheetConnection q α)
    (hc : IsCriticalSheet q κ α) (hκ : IsLoopProfile κ) (hg : IsSheetFrame q α g U V T)
    (him : ∀ t, (U t).im = 0 ∧ (V t).im = 0) {x : ℝ × ℂ} (hx : x ∈ sheet)
    (h1 : x.2.re ∈ Ico (0 : ℝ) 1) (h2 : x.2.im ∈ Ico (0 : ℝ) 1) (v w : ℝ × ℂ) :
    formCurvature α x v w = 0 := by
  have key : ∀ {k : Fin 2} {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → κ k x.1 r ≠ 0 →
      r ∈ Ioo (1 / 8 : ℝ) (7 / 8) := fun {k r} hr h => by
    constructor
    · refine lt_of_not_ge fun h3 => h (hκ.eq_zero k _ r (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [hr.1]
    · refine lt_of_not_ge fun h3 => h ?_
      have h4 := hκ.add_one k x.1 (r - 1)
      rw [sub_add_cancel] at h4
      rw [h4]
      refine hκ.eq_zero k _ _ (abs_le.2 ⟨?_, ?_⟩) <;> linarith [hr.2]
  have hconj : ∀ {g X : ℍ[ℝ]}, ‖g‖ = 1 → g⁻¹ * X * g = 0 → X = 0 := fun {g X} hg h => by
    have hg0 : g ≠ 0 := norm_ne_zero_iff.1 (by simp [hg])
    simpa [hg0] using h
  refine formCurvature_eq_zero_of_basis (fun s s' => hc.curvature_slice x s s' hx) ?_ ?_ v w
  · rw [hc.curvature_one x hx]
    rcases eq_or_ne (κ 0 x.1 x.2.re) 0 with h | h
    · rw [h, zero_smul]
    · have hx' : x ∈ vertical := key h1 h
      have h3 := hg.conj_loopTransport_I hα hx'
      rw [(him x.1).2] at h3
      rw [hconj (hg.isFrameAlong.norm_eq_one x (Or.inr hx')) h3, smul_zero]
  · rw [hc.curvature_I x hx]
    rcases eq_or_ne (κ 1 x.1 x.2.im) 0 with h | h
    · rw [h, zero_smul]
    · have hx' : x ∈ horizontal := key h2 h
      have h3 := hg.conj_loopTransport_one hα hx'
      rw [(him x.1).1] at h3
      rw [hconj (hg.isFrameAlong.norm_eq_one x (Or.inl hx')) h3, smul_zero]

end FurtherProofs.PropertyP
