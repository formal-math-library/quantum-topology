/-
Critical points of the perturbed Chern-Simons function on a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Algebra
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Holonomy
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Critical points on a sheet

The perturbation on a sheet belongs to the loops in the two directions of the plane, near the middle
of the strips and at different times.  On a critical point the curvature is a multiple of the
imaginary part of the holonomy of the loop through the point.  If the perturbation is small and the
holonomy of the circle is a square root of `-1`, a critical point is flat, and the holonomies of the
loops are real.

## Main definitions

* `FurtherProofs.PropertyP.IsLoopProfile κ`: the weights of the loops.
* `FurtherProofs.PropertyP.IsCriticalSheet q κ α`: the equation.

## Main results

* `FurtherProofs.PropertyP.IsCriticalSheet.hasDerivAt_fst`, `hasDerivAt_snd`: the change of the
  holonomies with the time.
-/

open scoped ContDiff Quaternion Topology
open Set MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- The weights of the loops of the perturbation: the first family of loops, which run in the
imaginary direction at the real part `r`, lives in the first half of the time, the second one in the
second half. -/
structure IsLoopProfile (κ : Fin 2 → ℝ → ℝ → ℝ) : Prop where
  contDiff (k : Fin 2) : ContDiff ℝ ∞ fun x : ℝ × ℝ => κ k x.1 x.2
  add_time (k : Fin 2) (t r : ℝ) : κ k (t + 1) r = κ k t r
  add_one (k : Fin 2) (t r : ℝ) : κ k t (r + 1) = κ k t r
  eq_zero (k : Fin 2) (t r : ℝ) : |r| ≤ 1 / 4 → κ k t r = 0
  eq_zero_fst (t r : ℝ) : t ∈ Icc (1 / 2 : ℝ) 1 → κ 0 t r = 0
  eq_zero_snd (t r : ℝ) : t ∈ Icc (0 : ℝ) (1 / 2) → κ 1 t r = 0

/-- The total weight at a time. -/
def loopWeight (κ : Fin 2 → ℝ → ℝ → ℝ) (k : Fin 2) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, κ k t (1 / 5 + r)

/-- The equation of a critical point in the coordinates of a sheet. -/
structure IsCriticalSheet (q : Fin 3 → ℍ[ℝ]) (κ : Fin 2 → ℝ → ℝ → ℝ)
    (α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]) : Prop where
  curvature_slice (x : ℝ × ℂ) (s s' : ℂ) : x ∈ sheet → formCurvature α x (slice s) (slice s') = 0
  curvature_one (x : ℝ × ℂ) : x ∈ sheet → formCurvature α x (slice 1) (1, 0) =
    κ 0 x.1 x.2.re • ((q 2)⁻¹ * loopTransport α (slice Complex.I) x).im
  curvature_I (x : ℝ × ℂ) : x ∈ sheet → formCurvature α x (slice Complex.I) (1, 0) =
    κ 1 x.1 x.2.im • ((q 1)⁻¹ * loopTransport α (slice 1) x).im

variable {q : Fin 3 → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]}
  {g : ℝ × ℂ → ℍ[ℝ]} {U V : ℝ → ℍ[ℝ]} {T : ℍ[ℝ]}

theorem IsLoopProfile.add_int (hκ : IsLoopProfile κ) (k : Fin 2) (t r : ℝ) (m n : ℤ) :
    κ k (t + m) (r + n) = κ k t r := by
  have h1 : Function.Periodic (fun t => κ k t (r + n)) 1 := fun t => hκ.add_time k t _
  have h2 : Function.Periodic (fun r => κ k t r) 1 := hκ.add_one k t
  have h3 := h1.int_mul m t
  have h4 := h2.int_mul n r
  simp only [mul_one] at h3 h4
  rw [h3, h4]

/-- A profile vanishes off the loops. -/
theorem IsLoopProfile.eq_zero_of_abs_le (hκ : IsLoopProfile κ) (k : Fin 2) (t : ℝ) {r : ℝ} {m : ℤ}
    (h : |r - m| ≤ 1 / 4) : κ k t r = 0 := by
  have h1 := hκ.add_int k t r 0 (-m)
  rw [Int.cast_zero, add_zero, Int.cast_neg, ← sub_eq_add_neg] at h1
  rw [← h1]
  exact hκ.eq_zero k t _ h

theorem IsLoopProfile.const_mul (hκ : IsLoopProfile κ) (c : Fin 2 → ℝ) :
    IsLoopProfile fun k t r => c k * κ k t r :=
  ⟨fun k => contDiff_const.mul (hκ.contDiff k), fun k t r => by rw [hκ.add_time],
    fun k t r => by rw [hκ.add_one], fun k t r h => by rw [hκ.eq_zero k t r h, mul_zero],
    fun t r h => by rw [hκ.eq_zero_fst t r h, mul_zero],
    fun t r h => by rw [hκ.eq_zero_snd t r h, mul_zero]⟩

theorem IsLoopProfile.continuous (hκ : IsLoopProfile κ) (k : Fin 2) :
    Continuous fun x : ℝ × ℝ => κ k x.1 x.2 := (hκ.contDiff k).continuous

/-- Conjugation commutes with the imaginary part. -/
theorem im_conj {g : ℍ[ℝ]} (hg : g ≠ 0) (X : ℍ[ℝ]) : (g * X * g⁻¹).im = g * X.im * g⁻¹ := by
  have h : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
    simp only [Quaternion.re_mul]
    ring
  have h1 : (g * X.im * g⁻¹).re = 0 := by
    rw [h, ← mul_assoc, inv_mul_cancel₀ hg, one_mul, Quaternion.re_im]
  have h2 : g * X * g⁻¹ = X.re + g * X.im * g⁻¹ := by
    conv_lhs => rw [← X.re_add_im, mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc,
      mul_inv_cancel₀ hg, mul_one]
  rw [h2]
  ext <;> simp [h1]

/-- The weights vanish outside of the strip. -/
theorem IsLoopProfile.mem_Ioo (hκ : IsLoopProfile κ) {k : Fin 2} {t τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : κ k t (1 / 5 + τ) ≠ 0) : 1 / 5 + τ ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  refine ⟨by linarith [hτ.1], lt_of_not_ge fun h1 => h ?_⟩
  have h2 := hκ.add_one k t (1 / 5 + τ - 1)
  rw [sub_add_cancel] at h2
  rw [h2]
  exact hκ.eq_zero k t _ (abs_le.2 ⟨by linarith, by linarith [hτ.2]⟩)

/-- The loops in the imaginary direction in the frame. -/
theorem IsSheetFrame.conj_loopTransport_I (hα : IsSheetConnection q α)
    (hg : IsSheetFrame q α g U V T) {x : ℝ × ℂ} (hx : x ∈ vertical) :
    (g x)⁻¹ * ((q 2)⁻¹ * loopTransport α (slice Complex.I) x).im * g x = (V x.1).im := by
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one _ (Or.inr hx)])
  have hq0 : q 2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 2])
  have h1 := loopTransport_mul
    (hα.isConnectionOn.mono (subset_union_right.trans cross_subset_sheet)) isOpen_vertical
    (hg.isFrameAlong.mono subset_union_right) (x := x) (v := Complex.I)
    fun s => by simpa [vertical] using hx
  rw [slice_apply, hg.add_I x hx, ← eq_mul_inv_iff_mul_eq₀ hg0] at h1
  rw [slice_apply, h1, mul_assoc (q 2), mul_assoc (q 2), inv_mul_cancel_left₀ hq0, im_conj hg0]
  simp [mul_assoc, hg0]

/-- The loops in the real direction in the frame. -/
theorem IsSheetFrame.conj_loopTransport_one (hα : IsSheetConnection q α)
    (hg : IsSheetFrame q α g U V T) {x : ℝ × ℂ} (hx : x ∈ horizontal) :
    (g x)⁻¹ * ((q 1)⁻¹ * loopTransport α (slice 1) x).im * g x = (U x.1).im := by
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one _ (Or.inl hx)])
  have hq0 : q 1 ≠ 0 := norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 1])
  have h1 := loopTransport_mul (hα.isConnectionOn.mono (subset_union_left.trans cross_subset_sheet))
    isOpen_horizontal (hg.isFrameAlong.mono subset_union_left) (x := x) (v := 1)
    fun s => by simpa [horizontal] using hx
  rw [slice_apply, hg.add_one x hx, ← eq_mul_inv_iff_mul_eq₀ hg0] at h1
  rw [slice_apply, h1, mul_assoc (q 1), mul_assoc (q 1), inv_mul_cancel_left₀ hq0, im_conj hg0]
  simp [mul_assoc, hg0]

/-- **The first holonomy** of a critical point changes by the second one. -/
theorem IsCriticalSheet.hasDerivAt_fst (hα : IsSheetConnection q α) (hc : IsCriticalSheet q κ α)
    (hκ : IsLoopProfile κ) (hg : IsSheetFrame q α g U V T) (t : ℝ) :
    HasDerivAt U (U t * (loopWeight κ 0 t • (V t).im)) t := by
  have hseg : ∀ τ : ℝ, (t, sheetCenter) + τ • slice 1 ∈ cross := fun τ => Or.inl (by
    norm_num [horizontal, sheetCenter])
  refine hg.hasDerivAt_holonomy hα (W := horizontal) (v := 1) (p := q 1)
    (norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 1])) hα.add_one hg.add_one center_mem_horizontal
    (fun τ _ => hseg τ) (κ := fun τ => κ 0 t (1 / 5 + τ))
    ((hκ.continuous 0).comp (continuous_const.prodMk (continuous_const.add continuous_id)))
    fun τ hτ => ?_
  rw [hc.curvature_one _ (cross_subset_sheet (hseg τ)), mul_smul_comm, smul_mul_assoc]
  have hy1 : ((t, sheetCenter) + τ • slice 1).1 = t := by simp
  have hy2 : ((t, sheetCenter) + τ • slice 1).2.re = 1 / 5 + τ := by simp [sheetCenter]
  rw [hy2, hy1]
  rcases eq_or_ne (κ 0 t (1 / 5 + τ)) 0 with h | h
  · rw [h, zero_smul, zero_smul]
  · have h1 : (t, sheetCenter) + τ • slice 1 ∈ vertical := by
      show _ ∈ Ioo (1 / 8 : ℝ) (7 / 8)
      rw [hy2]
      exact hκ.mem_Ioo hτ h
    rw [hg.conj_loopTransport_I hα h1, hy1]

/-- **The second holonomy** of a critical point changes by the first one. -/
theorem IsCriticalSheet.hasDerivAt_snd (hα : IsSheetConnection q α) (hc : IsCriticalSheet q κ α)
    (hκ : IsLoopProfile κ) (hg : IsSheetFrame q α g U V T) (t : ℝ) :
    HasDerivAt V (V t * (loopWeight κ 1 t • (U t).im)) t := by
  have hseg : ∀ τ : ℝ, (t, sheetCenter) + τ • slice Complex.I ∈ cross := fun τ => Or.inr (by
    norm_num [vertical, sheetCenter])
  refine hg.hasDerivAt_holonomy hα (W := vertical) (v := Complex.I) (p := q 2)
    (norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 2])) hα.add_I hg.add_I center_mem_vertical
    (fun τ _ => hseg τ) (κ := fun τ => κ 1 t (1 / 5 + τ))
    ((hκ.continuous 1).comp (continuous_const.prodMk (continuous_const.add continuous_id)))
    fun τ hτ => ?_
  rw [hc.curvature_I _ (cross_subset_sheet (hseg τ)), mul_smul_comm, smul_mul_assoc]
  have hy1 : ((t, sheetCenter) + τ • slice Complex.I).1 = t := by simp
  have hy2 : ((t, sheetCenter) + τ • slice Complex.I).2.im = 1 / 5 + τ := by simp [sheetCenter]
  rw [hy2, hy1]
  rcases eq_or_ne (κ 1 t (1 / 5 + τ)) 0 with h | h
  · rw [h, zero_smul, zero_smul]
  · have h1 : (t, sheetCenter) + τ • slice Complex.I ∈ horizontal := by
      show _ ∈ Ioo (1 / 8 : ℝ) (7 / 8)
      rw [hy2]
      exact hκ.mem_Ioo hτ h
    rw [hg.conj_loopTransport_one hα h1, hy1]

/-- The solution of the equation `X' = k X w` with a constant quaternion `w`. -/
theorem eq_mul_exp_of_hasDerivAt {X : ℝ → ℍ[ℝ]} {k : ℝ → ℝ} (hk : Continuous k) {w : ℍ[ℝ]}
    {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, HasDerivAt X (X t * (k t • w)) t) :
    X b = X a * NormedSpace.exp ((∫ t in a..b, k t) • w) := by
  have hK : ∀ t, HasDerivAt (fun t => -∫ s in a..t, k s) (-k t) t := fun t =>
    (hk.integral_hasStrictDerivAt a t).hasDerivAt.neg
  have hY : ∀ t ∈ Icc a b, HasDerivAt
      (fun t => X t * NormedSpace.exp ((-∫ s in a..t, k s) • w)) 0 t := fun t ht => by
    refine ((h t ht).mul ((hasDerivAt_exp_smul_const' w _).scomp t (hK t))).congr_deriv ?_
    simp [mul_assoc]
  have h1 := constant_of_has_deriv_right_zero
    (fun t ht => (hY t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hY t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b (right_mem_Icc.2 hab)
  simp only [intervalIntegral.integral_same, neg_zero, zero_smul, NormedSpace.exp_zero,
    mul_one] at h1
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  rw [← h1, neg_smul, NormedSpace.exp_neg,
    inv_mul_cancel_right₀ (NormedSpace.isUnit_exp _).ne_zero]

/-- The holonomy of the time conjugates the holonomies of the slices after one period, up to the
sign by which the quaternions of the translations commute. -/
theorem IsSheetFrame.mul_holonomy_add_one (hα : IsSheetConnection q α)
    (hg : IsSheetFrame q α g U V T) {v : ℂ} {p : ℍ[ℝ]} (hp : p ≠ 0) {X : ℝ → ℍ[ℝ]}
    (hv : ∀ t, (t, sheetCenter + v) ∈ cross)
    (hX : ∀ t, g (t, sheetCenter + v) = p * g (t, sheetCenter) * X t) {s : ℝ}
    (hs : q 0 * p = s • (p * q 0)) (t : ℝ) : T * X (t + 1) = s • (X t * T) := by
  have hq0 : q 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 0])
  have hg0 : g (t, sheetCenter) ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one _ (center_mem_cross t)])
  have h1 := hg.add_time _ (hv t)
  have h2 := hg.add_time _ (center_mem_cross t)
  simp only [Prod.mk_add_mk, add_zero] at h1 h2
  rw [hX, hX, h2] at h1
  have h3 : p * q 0 * g (t, sheetCenter) * (T * X (t + 1)) =
      p * q 0 * g (t, sheetCenter) * (s • (X t * T)) := by
    rw [mul_smul_comm, ← smul_mul_assoc, ← smul_mul_assoc, ← hs]
    simpa only [mul_assoc] using h1
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hp hq0) hg0) h3

theorem center_add_one_mem_cross (t : ℝ) : (t, sheetCenter + 1) ∈ cross :=
  Or.inl (by norm_num [horizontal, sheetCenter])

theorem center_add_I_mem_cross (t : ℝ) : (t, sheetCenter + Complex.I) ∈ cross :=
  Or.inr (by norm_num [vertical, sheetCenter])

theorem IsSheetFrame.center_add_one (hg : IsSheetFrame q α g U V T) (t : ℝ) :
    g (t, sheetCenter + 1) = q 1 * g (t, sheetCenter) * U t := by
  simpa using hg.add_one _ (center_mem_horizontal t)

theorem IsSheetFrame.center_add_I (hg : IsSheetFrame q α g U V T) (t : ℝ) :
    g (t, sheetCenter + Complex.I) = q 2 * g (t, sheetCenter) * V t := by
  simpa using hg.add_I _ (center_mem_vertical t)

/-- The holonomies are unit quaternions. -/
theorem IsSheetFrame.norm_fst (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T) (t : ℝ) :
    ‖U t‖ = 1 := by
  have h := congrArg norm (hg.center_add_one t)
  rwa [norm_mul, norm_mul, hα.norm_eq_one, hg.isFrameAlong.norm_eq_one _ (center_mem_cross t),
    hg.isFrameAlong.norm_eq_one _ (center_add_one_mem_cross t), one_mul, one_mul, eq_comm] at h

theorem IsSheetFrame.norm_snd (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T) (t : ℝ) :
    ‖V t‖ = 1 := by
  have h := congrArg norm (hg.center_add_I t)
  rwa [norm_mul, norm_mul, hα.norm_eq_one, hg.isFrameAlong.norm_eq_one _ (center_mem_cross t),
    hg.isFrameAlong.norm_eq_one _ (center_add_I_mem_cross t), one_mul, one_mul, eq_comm] at h

theorem IsSheetFrame.norm_time (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T) :
    ‖T‖ = 1 := by
  have h := congrArg norm (hg.add_time _ (center_mem_cross 0))
  simp only [Prod.mk_add_mk, add_zero] at h
  rwa [norm_mul, norm_mul, hα.norm_eq_one, hg.isFrameAlong.norm_eq_one _ (center_mem_cross _),
    hg.isFrameAlong.norm_eq_one _ (center_mem_cross _), one_mul, one_mul, eq_comm] at h

theorem IsSheetFrame.mul_fst_add_one (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T)
    {s : ℝ} (hs : q 0 * q 1 = s • (q 1 * q 0)) (t : ℝ) : T * U (t + 1) = s • (U t * T) :=
  hg.mul_holonomy_add_one hα (norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 1]))
    center_add_one_mem_cross hg.center_add_one hs t

theorem IsSheetFrame.mul_snd_add_one (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T)
    {s : ℝ} (hs : q 0 * q 2 = s • (q 2 * q 0)) (t : ℝ) : T * V (t + 1) = s • (V t * T) :=
  hg.mul_holonomy_add_one hα (norm_ne_zero_iff.1 (by simp [hα.norm_eq_one 2]))
    center_add_I_mem_cross hg.center_add_I hs t

/-- The strength of the perturbation: the total weights are small and not zero. -/
def IsSmallProfile (κ : Fin 2 → ℝ → ℝ → ℝ) : Prop :=
  ∀ k, 0 < |∫ t in (0 : ℝ)..1, loopWeight κ k t| ∧ |∫ t in (0 : ℝ)..1, loopWeight κ k t| < 2

theorem IsSmallProfile.const_mul_of_abs_le_one (hκ : IsSmallProfile κ) {c : Fin 2 → ℝ}
    (hc : ∀ k, c k ≠ 0) (hc' : ∀ k, |c k| ≤ 1) : IsSmallProfile fun k t r => c k * κ k t r :=
  fun k => by
    simp only [loopWeight, intervalIntegral.integral_const_mul, abs_mul]
    exact ⟨mul_pos (abs_pos.2 (hc k)) (hκ k).1,
      (mul_le_of_le_one_left (abs_nonneg _) (hc' k)).trans_lt (hκ k).2⟩

theorem IsSmallProfile.const_mul (hκ : IsSmallProfile κ) {c : Fin 2 → ℝ} (hc : ∀ k, |c k| = 1) :
    IsSmallProfile fun k t r => c k * κ k t r :=
  hκ.const_mul_of_abs_le_one (fun k => abs_pos.1 ((hc k).symm ▸ one_pos)) fun k => (hc k).le

theorem IsLoopProfile.continuous_loopWeight (hκ : IsLoopProfile κ) (k : Fin 2) :
    Continuous (loopWeight κ k) := by
  have h0 : Continuous fun x : ℝ × ℝ => (x.1, 1 / 5 + x.2) := by fun_prop
  have h : Continuous fun x : ℝ × ℝ => κ k x.1 (1 / 5 + x.2) := (hκ.continuous k).comp h0
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t r => κ k t (1 / 5 + r)) h 0 1

/-- **The holonomies of the loops of a critical point are real.** -/
theorem IsCriticalSheet.im_eq_zero (hα : IsSheetConnection q α) (hc : IsCriticalSheet q κ α)
    (hκ : IsLoopProfile κ) (hκ' : IsSmallProfile κ) (hg : IsSheetFrame q α g U V T)
    (hT : T * T = -1) (h1 : q 0 * q 1 = q 1 * q 0) (h2 : q 0 * q 2 = q 2 * q 0) (t : ℝ) :
    (U t).im = 0 ∧ (V t).im = 0 := by
  have hU := hc.hasDerivAt_fst hα hκ hg
  have hV := hc.hasDerivAt_snd hα hκ hg
  have hw0 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, loopWeight κ 0 t = 0 := fun t ht => by
    simp [loopWeight, hκ.eq_zero_fst t _ ht]
  have hw1 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), loopWeight κ 1 t = 0 := fun t ht => by
    simp [loopWeight, hκ.eq_zero_snd t _ ht]
  have hi := fun k a b => (hκ.continuous_loopWeight k).intervalIntegrable (μ := volume) a b
  -- in each half of the time one of the holonomies is constant
  have hV0 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), V t = V 0 := constant_of_has_deriv_right_zero
    (fun t _ => (hV t).continuousAt.continuousWithinAt) fun t ht => by
      have h := (hV t).hasDerivWithinAt (s := Ici t)
      rwa [hw1 t (Ico_subset_Icc_self ht), zero_smul, mul_zero] at h
  have hU1 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, U t = U (1 / 2) := constant_of_has_deriv_right_zero
    (fun t _ => (hU t).continuousAt.continuousWithinAt) fun t ht => by
      have h := (hU t).hasDerivWithinAt (s := Ici t)
      rwa [hw0 t (Ico_subset_Icc_self ht), zero_smul, mul_zero] at h
  have hU0 : ∀ b ∈ Icc (0 : ℝ) (1 / 2), U b =
      U 0 * NormedSpace.exp ((∫ t in (0 : ℝ)..b, loopWeight κ 0 t) • (V 0).im) := fun b hb =>
    eq_mul_exp_of_hasDerivAt (hκ.continuous_loopWeight 0) hb.1 fun t ht => by
      rw [← hV0 t ⟨ht.1, ht.2.trans hb.2⟩]
      exact hU t
  have hV1 : ∀ b ∈ Icc (1 / 2 : ℝ) 1, V b = V (1 / 2) *
      NormedSpace.exp ((∫ t in (1 / 2 : ℝ)..b, loopWeight κ 1 t) • (U (1 / 2)).im) := fun b hb =>
    eq_mul_exp_of_hasDerivAt (hκ.continuous_loopWeight 1) hb.1 fun t ht => by
      rw [← hU1 t ⟨ht.1, ht.2.trans hb.2⟩]
      exact hV t
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hhalf' : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  have hk : ∫ t in (0 : ℝ)..1 / 2, loopWeight κ 0 t = ∫ t in (0 : ℝ)..1, loopWeight κ 0 t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 0 (1 / 2)) (hi 0 (1 / 2) 1),
      intervalIntegral.integral_congr (g := 0) (a := 1 / 2) (b := 1) fun t ht => hw0 t (by
        rwa [uIcc_of_le hone.1] at ht)]
    simp
  have hl : ∫ t in (1 / 2 : ℝ)..1, loopWeight κ 1 t = ∫ t in (0 : ℝ)..1, loopWeight κ 1 t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 1 0 (1 / 2)) (hi 1 (1 / 2) 1),
      intervalIntegral.integral_congr (g := 0) (a := 0) (b := 1 / 2) fun t ht => hw1 t (by
        rwa [uIcc_of_le hhalf.1] at ht)]
    simp
  have hTU : ∀ t, -(T * U t * T) = U (t + 1) := fun t => by
    have h := hg.mul_fst_add_one hα (s := 1) (by rw [h1, one_smul]) t
    rw [mul_assoc, ← one_smul ℝ (U t * T), ← h, ← mul_assoc, hT, neg_one_mul, neg_neg]
  have hTV : ∀ t, -(T * V t * T) = V (t + 1) := fun t => by
    have h := hg.mul_snd_add_one hα (s := 1) (by rw [h2, one_smul]) t
    rw [mul_assoc, ← one_smul ℝ (V t * T), ← h, ← mul_assoc, hT, neg_one_mul, neg_neg]
  have h3 := im_eq_zero_of_holonomy (hg.norm_fst hα 0) (hg.norm_snd hα 0) hT
    (abs_pos.1 (hκ' 0).1) (hκ' 0).2 (abs_pos.1 (hκ' 1).1) (hκ' 1).2 (by
      rw [hTU, zero_add, hU1 1 hone, hU0 _ hhalf, hk]) (by
      rw [hTV, hTU, zero_add, hU1 1 hone, hV1 1 hone, hV0 _ hhalf, hl])
  have him : ∀ X : ℍ[ℝ], (-(T * X * T)).im = 0 ↔ X.im = 0 := fun X => by
    have hT0 : T ≠ 0 := fun h => by simp [h] at hT
    have hinv : T⁻¹ = -T := inv_eq_of_mul_eq_one_left (by rw [neg_mul, hT, neg_neg])
    have h := im_conj hT0 X
    rw [hinv, mul_neg] at h
    rw [h]
    simp [hT0]
  have hper : Function.Periodic (fun t => (U t).im = 0 ∧ (V t).im = 0) 1 := fun t => by
    simp only [← hTU, ← hTV, him]
  obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ one_pos t
  rw [hst]
  rcases le_total s (1 / 2) with h | h
  · have hs' : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs.1, h⟩
    rw [hU0 s hs', hV0 s hs', h3.2, smul_zero, NormedSpace.exp_zero, mul_one]
    exact ⟨h3.1, rfl⟩
  · have hs' : s ∈ Icc (1 / 2 : ℝ) 1 := ⟨h, hs.2.le⟩
    have h4 : U (1 / 2) = U 0 := by
      rw [hU0 _ hhalf, h3.2, smul_zero, NormedSpace.exp_zero, mul_one]
    rw [hU1 s hs', hV1 s hs', h4, h3.1, smul_zero, NormedSpace.exp_zero, mul_one, hV0 _ hhalf]
    exact ⟨rfl, h3.2⟩

end FurtherProofs.PropertyP
