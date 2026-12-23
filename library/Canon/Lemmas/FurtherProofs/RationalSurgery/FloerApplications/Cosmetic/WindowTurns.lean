/-
Turns of the exponential of a turning function along a loop crossing a band in two windows.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.PuncturedTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TurnFunctions
import Mathlib.Analysis.Complex.Convex

/-!
# Turns through windows

Along a loop which meets a band only in short windows, where the passages are constant, the
exponential of the turning function has, in each window, a real logarithm rising by at most those
passages.  The passages from `s` to `t` vanish off the interval between them and are constant on
it.  A function on a disc which vanishes exactly on a diameter and takes both signs has opposite
signs on the two halves.

## Main results

* `FarFloer.Cosmetic.crossCount_eq_zero`, `FarFloer.Cosmetic.crossCount_beside`: the passages.
* `FarFloer.Cosmetic.exists_sign_halves`: the signs on the halves of a disc.
* `FarFloer.Cosmetic.exists_window_lift`: one window.
* `FarFloer.Cosmetic.winds_eq_add_of_windows`: two windows.
-/

open scoped Topology Real
open Set Function PoleDegree FloerAnalysis FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

/-- No passage of angles which are not between the ends. -/
theorem crossCount_eq_zero {θ s t : ℝ} (h : ∀ n : ℤ, θ + n * (2 * π) ∉ uIcc s t) :
    crossCount θ s t = 0 := by
  have key : ∀ a b : ℝ, (∀ n : ℤ, θ + n * (2 * π) ∉ uIcc a b) →
      ⌊(b - θ) / (2 * π)⌋ ≤ ⌊(a - θ) / (2 * π)⌋ := fun a b hab => by
    by_contra! hlt
    refine hab ⌊(b - θ) / (2 * π)⌋ (mem_uIcc.2 (Or.inl ⟨?_, ?_⟩))
    · have h1 := Int.lt_floor_add_one ((a - θ) / (2 * π))
      have h2 : ((⌊(a - θ) / (2 * π)⌋ : ℤ) : ℝ) + 1 ≤ ⌊(b - θ) / (2 * π)⌋ := by
        exact_mod_cast hlt
      have h3 : (a - θ) / (2 * π) ≤ ⌊(b - θ) / (2 * π)⌋ := h1.le.trans h2
      rw [div_le_iff₀ Real.two_pi_pos] at h3
      linarith
    · have h1 := Int.floor_le ((b - θ) / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      linarith
  have h1 := key s t h
  have h2 := key t s fun n hn => h n (uIcc_comm t s ▸ hn)
  simp only [crossCount]
  omega

/-- Beside the start the passages vanish away from the end and are one, signed, towards it. -/
theorem crossCount_beside {s t h : ℝ} (hh : h ≠ 0) (hlt : |h| < |t - s|)
    (hsum : |h| + |t - s| < 2 * π) :
    crossCount (s + h) s t = if 0 < (t - s) * h then (if 0 < t - s then 1 else -1) else 0 := by
  have fl : ∀ x : ℝ, ∀ n : ℤ, n * (2 * π) ≤ x → x < (n + 1) * (2 * π) →
      ⌊x / (2 * π)⌋ = n := fun x n a b =>
    Int.floor_eq_iff.2 ⟨by rwa [le_div_iff₀ Real.two_pi_pos], by rwa [div_lt_iff₀ Real.two_pi_pos]⟩
  simp only [crossCount, show t - (s + h) = t - s - h by ring, show s - (s + h) = -h by ring]
  rcases lt_or_gt_of_ne (show t - s ≠ 0 from fun e => by
      rw [e, abs_zero] at hlt; linarith [abs_nonneg h]) with hd | hd <;>
    rcases lt_or_gt_of_ne hh with hneg | hpos
  · rw [abs_of_neg hd, abs_of_neg hneg] at hlt hsum
    rw [if_pos (mul_pos_of_neg_of_neg hd hneg), if_neg (not_lt.2 hd.le),
      fl _ (-1) (by push_cast; linarith) (by push_cast; linarith),
      fl _ 0 (by push_cast; linarith) (by push_cast; linarith)]
    rfl
  · rw [abs_of_neg hd, abs_of_pos hpos] at hlt hsum
    rw [if_neg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hd.le hpos.le)),
      fl _ (-1) (by push_cast; linarith) (by push_cast; linarith),
      fl _ (-1) (by push_cast; linarith) (by push_cast; linarith)]
    rfl
  · rw [abs_of_pos hd, abs_of_neg hneg] at hlt hsum
    rw [if_neg (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hd.le hneg.le)),
      fl _ 0 (by push_cast; linarith) (by push_cast; linarith),
      fl _ 0 (by push_cast; linarith) (by push_cast; linarith)]
    rfl
  · rw [abs_of_pos hd, abs_of_pos hpos] at hlt hsum
    rw [if_pos (mul_pos hd hpos), if_pos hd,
      fl _ 0 (by push_cast; linarith) (by push_cast; linarith),
      fl _ (-1) (by push_cast; linarith) (by push_cast; linarith)]
    rfl

/-- **The two halves of a disc.** -/
theorem exists_sign_halves {r : ℝ} {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.ball 0 r))
    (h0 : ∀ z ∈ Metric.ball (0 : ℂ) r, f z = 0 ↔ z.re = 0)
    (hpos : ∃ z ∈ Metric.ball (0 : ℂ) r, 0 < f z) (hneg : ∃ z ∈ Metric.ball (0 : ℂ) r, f z < 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r, z.re ≠ 0 → 0 < σ * z.re * f z := by
  have side : ∀ H : Set ℂ, Convex ℝ H → H ⊆ Metric.ball 0 r → (∀ z ∈ H, z.re ≠ 0) →
      ∀ a ∈ H, ∀ b ∈ H, f a < 0 → ¬0 < f b := fun H hH hsub hre a ha b hb hfa hfb => by
    obtain ⟨c, hc, e⟩ := hH.isPreconnected.intermediate_value ha hb (hf.mono hsub)
      (⟨hfa.le, hfb.le⟩ : (0 : ℝ) ∈ Icc (f a) (f b))
    exact hre c hc ((h0 c (hsub hc)).1 e)
  have sideR := side _ ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_gt 0))
    inter_subset_left fun z hz => ne_of_gt hz.2
  have sideL := side _ ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_lt 0))
    inter_subset_left fun z hz => ne_of_lt hz.2
  obtain ⟨p, hp, hfp⟩ := hpos
  obtain ⟨m, hm, hfm⟩ := hneg
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) r, z.re ≠ 0 → f z ≠ 0 := fun z hz h e => h ((h0 z hz).1 e)
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) r, f z ≠ 0 → z.re ≠ 0 := fun z hz h e => h ((h0 z hz).2 e)
  rcases lt_or_gt_of_ne (hre p hp hfp.ne') with hpl | hpr
  · refine ⟨-1, by norm_num, fun z hz hz0 => ?_⟩
    have hmr : 0 < m.re := (lt_or_gt_of_ne (hre m hm hfm.ne)).resolve_left fun h =>
      sideL m ⟨hm, h⟩ p ⟨hp, hpl⟩ hfm hfp
    rcases lt_or_gt_of_ne hz0 with hl | hr'
    · have : 0 < f z := (lt_or_gt_of_ne (hne z hz hz0)).resolve_left fun h =>
        sideL z ⟨hz, hl⟩ p ⟨hp, hpl⟩ h hfp
      nlinarith
    · have : f z < 0 := (lt_or_gt_of_ne (hne z hz hz0)).resolve_right fun h =>
        sideR m ⟨hm, hmr⟩ z ⟨hz, hr'⟩ hfm h
      nlinarith
  · refine ⟨1, by norm_num, fun z hz hz0 => ?_⟩
    have hml : m.re < 0 := (lt_or_gt_of_ne (hre m hm hfm.ne)).resolve_right fun h =>
      sideR m ⟨hm, h⟩ p ⟨hp, hpr⟩ hfm hfp
    rcases lt_or_gt_of_ne hz0 with hl | hr'
    · have : f z < 0 := (lt_or_gt_of_ne (hne z hz hz0)).resolve_right fun h =>
        sideL m ⟨hm, hml⟩ z ⟨hz, hl⟩ hfm h
      nlinarith
    · have : 0 < f z := (lt_or_gt_of_ne (hne z hz hz0)).resolve_left fun h =>
        sideR z ⟨hz, hr'⟩ p ⟨hp, hpr⟩ h hfp
      nlinarith

/-- **One window.**  Where a loop is in a band of height `e` with `c` passages, and only there
the turning function is not zero, it differs by integers from a continuous function which changes
over the window by at most `|c|`. -/
theorem exists_window_lift {a b : ℝ} (hab : a ≤ b) {D : ℝ → ℝ} (hD : ContinuousOn D (Icc a b))
    {e : ℝ} (he : 0 < e) {T : ℝ → ℝ} {c : ℤ}
    (hin : ∀ θ ∈ Icc a b, |D θ| ≤ e → T θ = -((c : ℝ) * bandStep e (D θ)))
    (hout : ∀ θ ∈ Icc a b, e < |D θ| → T θ = 0) (ha : T a = 0) (hb : T b = 0) :
    ∃ (Λ : ℝ → ℝ) (m : ℤ), Continuous Λ ∧ (∀ θ ∈ Icc a b, ∃ n : ℤ, Λ θ = T θ + n) ∧
      |m| ≤ |c| ∧ Λ b - Λ a = m := by
  set P : ℝ → ℝ := fun θ => projIcc a b hab θ
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  set φ : ℝ → ℝ := fun θ => max 0 (min 1 ((D (P θ) / e + 1) / 2))
  have hφ : Continuous φ := continuous_const.max (continuous_const.min
    (((hD.comp_continuous hP fun θ => (projIcc a b hab θ).2).div_const e).add
      continuous_const |>.div_const 2))
  have hval : ∀ θ ∈ Icc a b, φ θ = max 0 (min 1 ((D θ / e + 1) / 2)) := fun θ hθ => by
    simp only [φ, P, projIcc_of_mem hab hθ]
  have hlift : ∀ θ ∈ Icc a b, ∃ n : ℤ, -((c : ℝ) * φ θ) = T θ + n := fun θ hθ => by
    rw [hval θ hθ]
    rcases le_or_gt |D θ| e with h | h
    · have h1 : -1 ≤ D θ / e := by rw [le_div_iff₀ he]; linarith [neg_abs_le (D θ)]
      have h2 : D θ / e ≤ 1 := by rw [div_le_one he]; exact (le_abs_self _).trans h
      rw [hin θ hθ h, min_eq_right (by linarith), max_eq_right (by linarith)]
      refine ⟨if 0 < D θ then -c else 0, ?_⟩
      simp only [bandStep]
      split_ifs <;> push_cast <;> ring
    · rw [hout θ hθ h]
      rcases lt_abs.1 h with h | h
      · refine ⟨-c, ?_⟩
        have : 1 < D θ / e := by rw [lt_div_iff₀ he]; linarith
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        simp
      · refine ⟨0, ?_⟩
        have : D θ / e < -1 := by rw [div_lt_iff₀ he]; linarith
        rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
        simp
  obtain ⟨na, hna⟩ := hlift a ⟨le_rfl, hab⟩
  obtain ⟨nb, hnb⟩ := hlift b ⟨hab, le_rfl⟩
  rw [ha, zero_add] at hna
  rw [hb, zero_add] at hnb
  refine ⟨fun θ => -((c : ℝ) * φ θ), nb - na, (continuous_const.mul hφ).neg, hlift, ?_, by
    push_cast; linarith⟩
  have h01 : ∀ θ, φ θ ∈ Icc (0 : ℝ) 1 := fun θ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hd : |φ b - φ a| ≤ 1 := abs_le.2
    ⟨by linarith [(h01 b).1, (h01 a).2], by linarith [(h01 b).2, (h01 a).1]⟩
  have : |((nb - na : ℤ) : ℝ)| ≤ |(c : ℝ)| := by
    rw [show ((nb - na : ℤ) : ℝ) = -((c : ℝ) * (φ b - φ a)) by push_cast; linarith, abs_neg,
      abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hd
  exact_mod_cast this

/-- **Two windows.**  A periodic real function which differs by integers from continuous functions
in two windows, rising by `m₁` and `m₂`, and is zero outside, has an exponential turning
`m₁ + m₂` times. -/
theorem winds_eq_add_of_windows {T Λ₁ Λ₂ : ℝ → ℝ} (hT : Periodic T (2 * π)) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₁₂ : b₁ ≤ a₂) (h₂ : a₂ ≤ b₂) (h₂₁ : b₂ ≤ a₁ + 2 * π)
    (hΛ₁ : Continuous Λ₁) (hΛ₂ : Continuous Λ₂) (e₁ : ∀ θ ∈ Icc a₁ b₁, ∃ n : ℤ, Λ₁ θ = T θ + n)
    (e₂ : ∀ θ ∈ Icc a₂ b₂, ∃ n : ℤ, Λ₂ θ = T θ + n)
    (hout : ∀ θ ∈ Icc b₁ a₂ ∪ Icc b₂ (a₁ + 2 * π), T θ = 0) {m₁ m₂ n : ℤ}
    (d₁ : Λ₁ b₁ - Λ₁ a₁ = m₁) (d₂ : Λ₂ b₂ - Λ₂ a₂ = m₂)
    (hn : Winds (fun θ => Complex.exp (2 * π * Complex.I * T θ)) n) : n = m₁ + m₂ := by
  set P₁ : ℝ → ℝ := fun θ => projIcc a₁ b₁ h₁ θ
  set P₂ : ℝ → ℝ := fun θ => projIcc a₂ b₂ h₂ θ
  set Λ : ℝ → ℝ := fun θ => (Λ₁ (P₁ θ) - Λ₁ a₁) + (Λ₂ (P₂ θ) - Λ₂ a₂) with hΛdef
  have hΛ : Continuous Λ := ((hΛ₁.comp (continuous_subtype_val.comp continuous_projIcc)).sub
    continuous_const).add
    ((hΛ₂.comp (continuous_subtype_val.comp continuous_projIcc)).sub continuous_const)
  have hTa₁ : T a₁ = 0 := by
    rw [← hT a₁]
    exact hout _ (Or.inr ⟨h₂₁, le_rfl⟩)
  have hTa₂ : T a₂ = 0 := hout _ (Or.inl ⟨h₁₂, le_rfl⟩)
  obtain ⟨n₁, hn₁⟩ := e₁ a₁ ⟨le_rfl, h₁⟩
  obtain ⟨n₂, hn₂⟩ := e₂ a₂ ⟨le_rfl, h₂⟩
  rw [hTa₁, zero_add] at hn₁
  rw [hTa₂, zero_add] at hn₂
  have hint : ∀ θ ∈ Icc a₁ (a₁ + 2 * π), ∃ k : ℤ, Λ θ = T θ + k := by
    intro θ hθ
    simp only [hΛdef, P₁, P₂]
    rcases le_total θ b₁ with c₁ | c₁
    · obtain ⟨k, hk⟩ := e₁ θ ⟨hθ.1, c₁⟩
      rw [projIcc_of_mem h₁ ⟨hθ.1, c₁⟩, projIcc_of_le_left h₂ (c₁.trans h₁₂)]
      exact ⟨k - n₁, by push_cast; linarith⟩
    rw [projIcc_of_right_le h₁ c₁]
    rcases le_total θ a₂ with c₂ | c₂
    · rw [projIcc_of_le_left h₂ c₂, hout θ (Or.inl ⟨c₁, c₂⟩)]
      exact ⟨m₁, by linarith⟩
    rcases le_total θ b₂ with c₃ | c₃
    · obtain ⟨k, hk⟩ := e₂ θ ⟨c₂, c₃⟩
      rw [projIcc_of_mem h₂ ⟨c₂, c₃⟩]
      exact ⟨m₁ + k - n₂, by push_cast; linarith⟩
    · rw [projIcc_of_right_le h₂ c₃, hout θ (Or.inr ⟨c₃, hθ.2⟩)]
      exact ⟨m₁ + m₂, by push_cast; linarith⟩
  have h := winds_eq_of_log (L := fun θ => 2 * π * Complex.I * (Λ θ : ℂ))
    (fun θ => by simp only [hT θ]) hn (b := a₁) (by fun_prop) fun θ hθ => by
      obtain ⟨k, hk⟩ := hint θ hθ
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
      rw [hk]
      push_cast
      ring
  have e : Λ (a₁ + 2 * π) - Λ a₁ = (m₁ + m₂ : ℤ) := by
    simp only [hΛdef, P₁, P₂]
    rw [projIcc_of_right_le h₁ (h₁₂.trans (h₂.trans h₂₁)), projIcc_of_right_le h₂ h₂₁,
      projIcc_left, projIcc_of_le_left h₂ (h₁.trans h₁₂)]
    push_cast
    linarith
  rw [← mul_sub, ← Complex.ofReal_sub, e, mul_comm ((n : ℂ))] at h
  have := mul_left_cancel₀ Complex.two_pi_I_ne_zero h
  exact_mod_cast this.symm

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
