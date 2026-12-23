/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.BridgeArc.Bounds
import Canon.Lemmas.Knot.BridgeArc.LiftProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The image of a bridge

The single arc lemma replaces an arc `[s, t]` of a knot by a new arc which, in the normalised
parameter `v = 5 (τ - s) / (t - s)`, follows the first end piece of the old arc on `[0, 1]`,
runs over the chord on `[1, 4]` and follows the second end piece on `[4, 5]`, everything lifted
by `Knot.BridgeArc.bridgeLift`.  This file shows that the image of the new arc is the image of
the canonical bridge `Knot.BridgeArc.bridgeCurve` (`Knot.BridgeArc.image_eq_bridgeCurve`).

On the parameters `[1 / 4, 19 / 4]` the two curves coincide.  Near the two ends the new arc runs
through the end pieces of the old arc at its own pace, the canonical bridge at the pace of the
smooth transition function; there the lift vanishes and the two images are the same piece of a
clocked curve, by the intermediate value theorem.
-/

open Set

open scoped ContDiff

namespace Knot

namespace BridgeArc

/-- **The image of the new arc is the canonical bridge.**  Here `k` is the old knot, whose end
pieces `[s, s₁]`, `[t₁, t]` are the clocked curves `γ₁ ∘ f₁`, `γ₂ ∘ f₂`, the curve `c` is the
new knot and `a` is the change of parameter of `Knot.BridgeArc.exists_bridge_reparam`. -/
theorem image_eq_bridgeCurve {k c γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {f₁ f₂ a : ℝ → ℝ}
    {s s₁ t₁ t L : ℝ} (hs : s < s₁) (hst : s₁ < t₁) (ht : t₁ < t)
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hf₁d : ∀ σ ∈ Icc s s₁, 0 < deriv f₁ σ) (hf₂d : ∀ σ ∈ Icc t₁ t, 0 < deriv f₂ σ)
    (hγ₁ : ∀ σ ∈ Icc s s₁, k σ = γ₁ (f₁ σ)) (hγ₂ : ∀ σ ∈ Icc t₁ t, k σ = γ₂ (f₂ σ))
    (ha : Continuous a) (hmono : Monotone a) (has : a s = s) (hat : a t = t)
    (ha₁ : ∀ τ, 1 / 4 ≤ 5 * (τ - s) / (t - s) → 5 * (τ - s) / (t - s) ≤ 1 →
      a τ ∈ Icc s s₁ ∧ f₁ (a τ) =
        f₁ s + (f₁ s₁ - f₁ s) * Real.smoothTransition (5 * (τ - s) / (t - s)))
    (ha₂ : ∀ τ, 4 ≤ 5 * (τ - s) / (t - s) → 5 * (τ - s) / (t - s) ≤ 19 / 4 →
      a τ ∈ Icc t₁ t ∧ f₂ (a τ) =
        f₂ t₁ + (f₂ t - f₂ t₁) * Real.smoothTransition (5 * (τ - s) / (t - s) - 4))
    (hc₁ : ∀ τ ∈ Icc s t, 5 * (τ - s) / (t - s) ≤ 1 →
      c τ = k (a τ) +
        bridgeLift L (5 * (τ - s) / (t - s)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (hc₂ : ∀ τ, 1 ≤ 5 * (τ - s) / (t - s) → 5 * (τ - s) / (t - s) ≤ 4 →
      c τ = k s₁ + Real.smoothTransition (5 * (τ - s) / (t - s) - 2) • (k t₁ - k s₁) +
        bridgeLift L (5 * (τ - s) / (t - s)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (hc₃ : ∀ τ ∈ Icc s t, 4 ≤ 5 * (τ - s) / (t - s) →
      c τ = k (a τ) +
        bridgeLift L (5 * (τ - s) / (t - s)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) :
    c '' Icc s t = bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L '' Icc 0 5 := by
  have hT : 0 < t - s := by linarith
  -- the normalised parameter
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ → ℝ, v = fun τ => 5 * (τ - s) / (t - s) := ⟨_, rfl⟩
  have hvτ : ∀ τ, 5 * (τ - s) / (t - s) = v τ := fun τ => by rw [hvdef]
  simp only [hvτ] at ha₁ ha₂ hc₁ hc₂ hc₃
  have hvle : ∀ τ x, v τ ≤ x ↔ 5 * (τ - s) ≤ x * (t - s) := by
    intro τ x
    rw [hvdef]
    exact div_le_iff₀ hT
  have hlev : ∀ τ x, x ≤ v τ ↔ x * (t - s) ≤ 5 * (τ - s) := by
    intro τ x
    rw [hvdef]
    exact le_div_iff₀ hT
  have hvof : ∀ w, v (s + w * (t - s) / 5) = w := by
    intro w
    rw [hvdef]
    field_simp
    ring
  have hofmem : ∀ w ∈ Icc (0 : ℝ) 5, s + w * (t - s) / 5 ∈ Icc s t := by
    intro w hw
    constructor
    · nlinarith [hw.1]
    · nlinarith [hw.2]
  -- the clocks are monotone on the end pieces
  have hf₁mono : MonotoneOn f₁ (Icc s s₁) :=
    (strictMonoOn_of_deriv_pos (convex_Icc s s₁) hf₁.continuous.continuousOn
      (fun x hx => hf₁d x (interior_subset hx))).monotoneOn
  have hf₂mono : MonotoneOn f₂ (Icc t₁ t) :=
    (strictMonoOn_of_deriv_pos (convex_Icc t₁ t) hf₂.continuous.continuousOn
      (fun x hx => hf₂d x (interior_subset hx))).monotoneOn
  have hκω₁ : f₁ s ≤ f₁ s₁ := hf₁mono ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs.le
  have hκω₂ : f₂ t₁ ≤ f₂ t := hf₂mono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  -- the two curves coincide on the parameters `[1 / 4, 19 / 4]`
  have hpt : ∀ τ ∈ Icc s t, 1 / 4 ≤ v τ → v τ ≤ 19 / 4 →
      c τ = bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L (v τ) := by
    intro τ hτ h1 h2
    rcases le_or_gt (v τ) 1 with h3 | h3
    · obtain ⟨h4, h5⟩ := ha₁ τ h1 h3
      rw [hc₁ τ hτ h3, bridgeCurve_of_le _ _ _ _ _ _ _ (by linarith), hγ₁ _ h4, h5]
    · rcases le_or_gt (v τ) 4 with h4 | h4
      · rw [hc₂ τ h3.le h4, bridgeCurve_of_mem _ _ _ _ _ _ _ h3.le h4, hγ₁ s₁ ⟨hs.le, le_rfl⟩,
          hγ₂ t₁ ⟨le_rfl, ht.le⟩]
      · obtain ⟨h5, h6⟩ := ha₂ τ h4.le h2
        rw [hc₃ τ hτ h4.le, bridgeCurve_of_ge _ _ _ _ _ _ _ (by linarith), hγ₂ _ h5, h6]
  -- the first end
  obtain ⟨τq, hτqdef⟩ : ∃ τq : ℝ, τq = s + 1 / 4 * (t - s) / 5 := ⟨_, rfl⟩
  have hvτq : v τq = 1 / 4 := by rw [hτqdef, hvof]
  have hτq : τq ∈ Icc s t := by
    rw [hτqdef]
    exact hofmem _ ⟨by norm_num, by norm_num⟩
  obtain ⟨haq, hfaq⟩ := ha₁ τq hvτq.ge (by rw [hvτq]; norm_num)
  rw [hvτq] at hfaq
  have hleftmem : ∀ τ ∈ Icc s τq, a τ ∈ Icc s (a τq) := fun τ hτ =>
    ⟨has ▸ hmono hτ.1, hmono hτ.2⟩
  have hleftpt : ∀ τ ∈ Icc s τq, c τ = γ₁ (f₁ (a τ)) := by
    intro τ hτ
    have h1 : v τ ≤ 1 / 4 := by
      rw [← hvτq, hvle]
      have := (hlev τq (v τq)).1 le_rfl
      nlinarith [hτ.2]
    have h2 := hleftmem τ hτ
    rw [hc₁ τ ⟨hτ.1, hτ.2.trans hτq.2⟩ (by linarith), bridgeLift_of_le_half (by linarith),
      zero_smul, add_zero, hγ₁ _ ⟨h2.1, h2.2.trans haq.2⟩]
  have hleftcurve : ∀ w ∈ Icc (0 : ℝ) (1 / 4),
      bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L w =
        γ₁ (f₁ s + (f₁ s₁ - f₁ s) * Real.smoothTransition w) := by
    intro w hw
    rw [bridgeCurve_of_le _ _ _ _ _ _ _ (by linarith [hw.2]),
      bridgeLift_of_le_half (by linarith [hw.2]), zero_smul, add_zero]
  have hG₁ : Continuous fun w : ℝ => f₁ s + (f₁ s₁ - f₁ s) * Real.smoothTransition w :=
    continuous_const.add (continuous_const.mul Real.smoothTransition.continuous)
  have hleft₁ : ∀ τ ∈ Icc s τq, ∃ w ∈ Icc (0 : ℝ) (1 / 4),
      c τ = bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L w := by
    intro τ hτ
    have h2 := hleftmem τ hτ
    have hω : f₁ (a τ) ∈ Icc (f₁ s + (f₁ s₁ - f₁ s) * Real.smoothTransition 0)
        (f₁ s + (f₁ s₁ - f₁ s) * Real.smoothTransition (1 / 4)) := by
      rw [Real.smoothTransition.zero, mul_zero, add_zero, ← hfaq]
      exact ⟨hf₁mono ⟨le_rfl, hs.le⟩ ⟨h2.1, h2.2.trans haq.2⟩ h2.1,
        hf₁mono ⟨h2.1, h2.2.trans haq.2⟩ haq h2.2⟩
    obtain ⟨w, hw, hGw⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      hG₁.continuousOn hω
    exact ⟨w, hw, by rw [hleftpt τ hτ, hleftcurve w hw, ← hGw]⟩
  have hleft₂ : ∀ w ∈ Icc (0 : ℝ) (1 / 4), ∃ τ ∈ Icc s τq,
      c τ = bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L w := by
    intro w hw
    have h1 : 0 ≤ Real.smoothTransition w := Real.smoothTransition.nonneg w
    have h2 : Real.smoothTransition w ≤ Real.smoothTransition (1 / 4) :=
      Real.smoothTransition.monotone hw.2
    have hω : f₁ s + (f₁ s₁ - f₁ s) * Real.smoothTransition w ∈
        Icc ((f₁ ∘ a) s) ((f₁ ∘ a) τq) := by
      simp only [Function.comp_apply, has, hfaq]
      constructor
      · nlinarith
      · nlinarith
    obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc hτq.1
      (hf₁.continuous.comp ha).continuousOn hω
    refine ⟨τ, hτ, ?_⟩
    rw [hleftpt τ hτ, hleftcurve w hw]
    exact congrArg γ₁ hgτ
  -- the second end
  obtain ⟨τr, hτrdef⟩ : ∃ τr : ℝ, τr = s + 19 / 4 * (t - s) / 5 := ⟨_, rfl⟩
  have hvτr : v τr = 19 / 4 := by rw [hτrdef, hvof]
  have hτr : τr ∈ Icc s t := by
    rw [hτrdef]
    exact hofmem _ ⟨by norm_num, by norm_num⟩
  obtain ⟨har, hfar⟩ := ha₂ τr (by rw [hvτr]; norm_num) hvτr.le
  rw [hvτr] at hfar
  have hrightmem : ∀ τ ∈ Icc τr t, a τ ∈ Icc (a τr) t := fun τ hτ =>
    ⟨hmono hτ.1, hat ▸ hmono hτ.2⟩
  have hrightpt : ∀ τ ∈ Icc τr t, c τ = γ₂ (f₂ (a τ)) := by
    intro τ hτ
    have h1 : 19 / 4 ≤ v τ := by
      rw [← hvτr, hlev]
      have := (hvle τr (v τr)).1 le_rfl
      nlinarith [hτ.1]
    have h2 := hrightmem τ hτ
    rw [hc₃ τ ⟨hτr.1.trans hτ.1, hτ.2⟩ (by linarith),
      bridgeLift_of_ge_nine_half (by linarith), zero_smul, add_zero,
      hγ₂ _ ⟨har.1.trans h2.1, h2.2⟩]
  have hrightcurve : ∀ w ∈ Icc (19 / 4 : ℝ) 5,
      bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L w =
        γ₂ (f₂ t₁ + (f₂ t - f₂ t₁) * Real.smoothTransition (w - 4)) := by
    intro w hw
    rw [bridgeCurve_of_ge _ _ _ _ _ _ _ (by linarith [hw.1]),
      bridgeLift_of_ge_nine_half (by linarith [hw.1]), zero_smul, add_zero]
  have hG₂ : Continuous fun w : ℝ => f₂ t₁ + (f₂ t - f₂ t₁) * Real.smoothTransition (w - 4) :=
    continuous_const.add (continuous_const.mul
      (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)))
  have hS1 : Real.smoothTransition (5 - 4) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hright₁ : ∀ τ ∈ Icc τr t, ∃ w ∈ Icc (19 / 4 : ℝ) 5,
      c τ = bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L w := by
    intro τ hτ
    have h2 := hrightmem τ hτ
    have hω : f₂ (a τ) ∈ Icc (f₂ t₁ + (f₂ t - f₂ t₁) * Real.smoothTransition (19 / 4 - 4))
        (f₂ t₁ + (f₂ t - f₂ t₁) * Real.smoothTransition (5 - 4)) := by
      rw [hS1, mul_one, ← hfar, add_sub_cancel]
      exact ⟨hf₂mono har ⟨har.1.trans h2.1, h2.2⟩ h2.1,
        hf₂mono ⟨har.1.trans h2.1, h2.2⟩ ⟨ht.le, le_rfl⟩ h2.2⟩
    obtain ⟨w, hw, hGw⟩ := intermediate_value_Icc (show (19 / 4 : ℝ) ≤ 5 by norm_num)
      hG₂.continuousOn hω
    exact ⟨w, hw, by rw [hrightpt τ hτ, hrightcurve w hw, ← hGw]⟩
  have hright₂ : ∀ w ∈ Icc (19 / 4 : ℝ) 5, ∃ τ ∈ Icc τr t,
      c τ = bridgeCurve γ₁ γ₂ (f₁ s) (f₁ s₁) (f₂ t₁) (f₂ t) L w := by
    intro w hw
    have h1 : Real.smoothTransition (w - 4) ≤ 1 := Real.smoothTransition.le_one _
    have h2 : Real.smoothTransition (19 / 4 - 4) ≤ Real.smoothTransition (w - 4) :=
      Real.smoothTransition.monotone (by linarith [hw.1])
    have hω : f₂ t₁ + (f₂ t - f₂ t₁) * Real.smoothTransition (w - 4) ∈
        Icc ((f₂ ∘ a) τr) ((f₂ ∘ a) t) := by
      simp only [Function.comp_apply, hat, hfar]
      constructor
      · nlinarith
      · nlinarith
    obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc hτr.2
      (hf₂.continuous.comp ha).continuousOn hω
    refine ⟨τ, hτ, ?_⟩
    rw [hrightpt τ hτ, hrightcurve w hw]
    exact congrArg γ₂ hgτ
  -- the two images
  apply Subset.antisymm
  · rintro _ ⟨τ, hτ, rfl⟩
    rcases le_or_gt (v τ) (1 / 4) with h1 | h1
    · have hτ' : τ ∈ Icc s τq := by
        refine ⟨hτ.1, ?_⟩
        have h2 := (hvle τ _).1 h1
        rw [hτqdef]
        nlinarith
      obtain ⟨w, hw, hcw⟩ := hleft₁ τ hτ'
      exact ⟨w, ⟨hw.1, by linarith [hw.2]⟩, hcw.symm⟩
    · rcases le_or_gt (v τ) (19 / 4) with h2 | h2
      · refine ⟨v τ, ⟨by linarith, by linarith⟩, (hpt τ hτ h1.le h2).symm⟩
      · have hτ' : τ ∈ Icc τr t := by
          refine ⟨?_, hτ.2⟩
          have h3 := (hlev τ _).1 h2.le
          rw [hτrdef]
          nlinarith
        obtain ⟨w, hw, hcw⟩ := hright₁ τ hτ'
        exact ⟨w, ⟨by linarith [hw.1], hw.2⟩, hcw.symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    rcases le_or_gt w (1 / 4) with h1 | h1
    · obtain ⟨τ, hτ, hcτ⟩ := hleft₂ w ⟨hw.1, h1⟩
      exact ⟨τ, ⟨hτ.1, hτ.2.trans hτq.2⟩, hcτ⟩
    · rcases le_or_gt w (19 / 4) with h2 | h2
      · refine ⟨s + w * (t - s) / 5, hofmem w hw, ?_⟩
        have h3 := hpt _ (hofmem w hw) (by rw [hvof]; exact h1.le) (by rw [hvof]; exact h2)
        rw [hvof] at h3
        exact h3
      · obtain ⟨τ, hτ, hcτ⟩ := hright₂ w ⟨h2.le, hw.2⟩
        exact ⟨τ, ⟨hτr.1.trans hτ.1, hτ.2⟩, hcτ⟩

end BridgeArc

end Knot
