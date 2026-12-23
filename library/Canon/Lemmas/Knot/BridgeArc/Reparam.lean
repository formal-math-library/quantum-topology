/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.ClockReparam
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The change of parameter of a bridge

An arc `[s, t]` of a knot is replaced by a bridge in three moves: the arc is run through up to
a parameter `s₁`, a chord is drawn from there to the point of parameter `t₁`, and the arc is run
through from `t₁` on. The parameter of the new arc is normalised to `v = 5 (τ - s) / (t - s)`,
and the two end pieces of the old arc come with clocks `f₁`, `f₂`, functions of the parameter
with positive derivative. This file gives the change of parameter `a` of the old arc which the
new arc follows.

## Main statements

* `Knot.BridgeArc.exists_bridge_reparam`: there is a smooth monotone `a`, the identity near `s`
  and near `t`, with `f₁ (a τ) = f₁ s + (f₁ s₁ - f₁ s) S v` for `v` in `[1 / 4, 1]`,
  `a τ = s₁ + (t₁ - s₁) S (v - 2)` for `v` in `[1, 4]` and
  `f₂ (a τ) = f₂ t₁ + (f₂ t - f₂ t₁) S (v - 4)` for `v` in `[4, 19 / 4]`, where `S` is the smooth
  transition; its derivative vanishes on the arc only for `v` in `[1, 2] ∪ [3, 4]`.
-/

open scoped ContDiff

open Set

namespace Knot

namespace BridgeArc

/-- **The change of parameter of the bridge.** For two clocks `f₁`, `f₂` with positive
derivative on the end pieces `[s, s₁]`, `[t₁, t]` of an arc `[s, t]`, there is a smooth monotone
`a`, the identity near `s` and `t`, which in the normalised parameter `v = 5 (τ - s) / (t - s)`
follows the clock `f₁ s + (f₁ s₁ - f₁ s) S v` on `[1/4, 1]`, is
`s₁ + (t₁ - s₁) S (v - 2)` on `[1, 4]` (so it stalls at `s₁` on `[1, 2]` and at `t₁` on
`[3, 4]`), follows the clock `f₂ t₁ + (f₂ t - f₂ t₁) S (v - 4)` on `[4, 19/4]`, and whose
derivative vanishes on the arc only for `v` in `[1, 2] ∪ [3, 4]`. -/
theorem exists_bridge_reparam {f₁ f₂ : ℝ → ℝ} {s s₁ t₁ t : ℝ} (hf₁ : ContDiff ℝ ∞ f₁)
    (hf₂ : ContDiff ℝ ∞ f₂) (hs : s < s₁) (hst : s₁ < t₁) (ht : t₁ < t)
    (hf₁d : ∀ σ ∈ Icc s s₁, 0 < deriv f₁ σ) (hf₂d : ∀ σ ∈ Icc t₁ t, 0 < deriv f₂ σ) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ Monotone a ∧
      (∃ η, 0 < η ∧ (∀ τ, τ < s + η → a τ = τ) ∧ ∀ τ, t - η < τ → a τ = τ) ∧
      (∀ τ, 1 / 4 ≤ 5 * (τ - s) / (t - s) → 5 * (τ - s) / (t - s) ≤ 1 →
        a τ ∈ Icc s s₁ ∧ f₁ (a τ) =
          f₁ s + (f₁ s₁ - f₁ s) * Real.smoothTransition (5 * (τ - s) / (t - s))) ∧
      (∀ τ, 1 ≤ 5 * (τ - s) / (t - s) → 5 * (τ - s) / (t - s) ≤ 4 →
        a τ = s₁ + (t₁ - s₁) * Real.smoothTransition (5 * (τ - s) / (t - s) - 2)) ∧
      (∀ τ, 4 ≤ 5 * (τ - s) / (t - s) → 5 * (τ - s) / (t - s) ≤ 19 / 4 →
        a τ ∈ Icc t₁ t ∧ f₂ (a τ) =
          f₂ t₁ + (f₂ t - f₂ t₁) * Real.smoothTransition (5 * (τ - s) / (t - s) - 4)) ∧
      ∀ τ ∈ Icc s t, deriv a τ = 0 → 5 * (τ - s) / (t - s) ∈ Icc (1 : ℝ) 2 ∪ Icc 3 4 := by
  have hD : 0 < t - s := by linarith
  -- the normalised parameter and the transitions along it
  have hvle : ∀ τ x : ℝ, x ≤ 5 * (τ - s) / (t - s) ↔ x * (t - s) ≤ 5 * (τ - s) :=
    fun τ x => le_div_iff₀ hD
  have hvge : ∀ τ x : ℝ, 5 * (τ - s) / (t - s) ≤ x ↔ 5 * (τ - s) ≤ x * (t - s) :=
    fun τ x => div_le_iff₀ hD
  have hvmono : ∀ e : ℝ, Monotone fun τ : ℝ => 5 * (τ - s) / (t - s) - e := fun e τ τ' h =>
    sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hD.le) e
  have hSsmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hvsmooth : ∀ e : ℝ, ContDiff ℝ ∞ fun τ : ℝ => 5 * (τ - s) / (t - s) - e := fun e =>
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).sub contDiff_const
  have hTsmooth : ∀ c₀ c₁ e : ℝ, ContDiff ℝ ∞ fun τ : ℝ =>
      c₀ + c₁ * Real.smoothTransition (5 * (τ - s) / (t - s) - e) := fun c₀ c₁ e =>
    contDiff_const.add (contDiff_const.mul (hSsmooth.comp (hvsmooth e)))
  have hTmono : ∀ c₀ c₁ e : ℝ, 0 ≤ c₁ → Monotone fun τ : ℝ =>
      c₀ + c₁ * Real.smoothTransition (5 * (τ - s) / (t - s) - e) := fun c₀ c₁ e hc τ τ' h =>
    add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (hvmono e h)) hc) c₀
  have hTderiv : ∀ c₀ c₁ e τ : ℝ, HasDerivAt (fun τ : ℝ =>
      c₀ + c₁ * Real.smoothTransition (5 * (τ - s) / (t - s) - e))
      (c₁ * (deriv Real.smoothTransition (5 * (τ - s) / (t - s) - e) * (5 / (t - s)))) τ := by
    intro c₀ c₁ e τ
    have hv : HasDerivAt (fun τ : ℝ => 5 * (τ - s) / (t - s) - e) (5 / (t - s)) τ := by
      have h := ((((hasDerivAt_id τ).sub_const s).const_mul 5).div_const (t - s)).sub_const e
      simpa using h
    have hS : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (5 * (τ - s) / (t - s) - e)) (5 * (τ - s) / (t - s) - e) :=
      ((hSsmooth.differentiable (by simp)) _).hasDerivAt
    exact ((hS.comp τ hv).const_mul c₁).const_add c₀
  have hTpos : ∀ c₀ c₁ e τ : ℝ, 0 < c₁ → 0 < 5 * (τ - s) / (t - s) - e →
      5 * (τ - s) / (t - s) - e < 1 → 0 < deriv (fun τ : ℝ =>
        c₀ + c₁ * Real.smoothTransition (5 * (τ - s) / (t - s) - e)) τ := by
    intro c₀ c₁ e τ hc h0 h1
    rw [(hTderiv c₀ c₁ e τ).deriv]
    exact mul_pos hc (mul_pos (Real.deriv_smoothTransition_pos h0 h1) (div_pos (by norm_num) hD))
  -- the clocks are strictly increasing on the end pieces
  have hmono₁ : StrictMonoOn f₁ (Icc s s₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc s s₁) hf₁.continuous.continuousOn
      fun x hx => hf₁d x (interior_subset hx)
  have hmono₂ : StrictMonoOn f₂ (Icc t₁ t) :=
    strictMonoOn_of_deriv_pos (convex_Icc t₁ t) hf₂.continuous.continuousOn
      fun x hx => hf₂d x (interior_subset hx)
  have hf₁lt : 0 < f₁ s₁ - f₁ s :=
    sub_pos.2 (hmono₁ (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs)
  have hf₂lt : 0 < f₂ t - f₂ t₁ :=
    sub_pos.2 (hmono₂ (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht)
  -- the first end piece
  obtain ⟨A₁, hA₁, hA₁m, ⟨s', hss', hs'τ, hA₁id⟩, hA₁c, hA₁d, hA₁d'⟩ :=
    SmoothReparam.exists_clock_reparam_left (f := f₁) (s := s) (s₁ := s₁)
      (θ := fun τ => f₁ s + (f₁ s₁ - f₁ s) * Real.smoothTransition (5 * (τ - s) / (t - s) - 0))
      (τ₀ := s + (t - s) / 20) (τ₁ := s + (t - s) / 10) hf₁ (hTsmooth _ _ 0) hs (by linarith)
      (by linarith) hf₁d (hTmono _ _ 0 hf₁lt.le)
      (fun τ hτ => by
        have h0 : 0 < Real.smoothTransition (5 * (τ - s) / (t - s) - 0) :=
          Real.smoothTransition.pos_of_pos (by
            rw [sub_zero]
            exact lt_of_lt_of_le (by norm_num) ((hvle τ (1 / 4)).2 (by linarith)))
        have h1 := Real.smoothTransition.le_one (5 * (τ - s) / (t - s) - 0)
        exact ⟨by nlinarith, by nlinarith⟩)
      (fun τ hτ => hTpos _ _ 0 τ hf₁lt
        (by
          rw [sub_zero]
          exact lt_of_lt_of_le (by norm_num) ((hvle τ (1 / 4)).2 (by linarith [hτ.1])))
        (by
          rw [sub_zero]
          exact lt_of_le_of_lt ((hvge τ (1 / 2)).2 (by linarith [hτ.2])) (by norm_num)))
  -- the second end piece
  obtain ⟨A₃, hA₃, hA₃m, ⟨t', hτt', ht't, hA₃id⟩, hA₃c, hA₃d, hA₃d'⟩ :=
    SmoothReparam.exists_clock_reparam_right (f := f₂) (t₁ := t₁) (t := t)
      (θ := fun τ => f₂ t₁ + (f₂ t - f₂ t₁) * Real.smoothTransition (5 * (τ - s) / (t - s) - 4))
      (τ₀ := s + 9 * (t - s) / 10) (τ₁ := s + 19 * (t - s) / 20) hf₂ (hTsmooth _ _ 4) ht
      (by linarith) (by linarith) hf₂d (hTmono _ _ 4 hf₂lt.le)
      (fun τ hτ => by
        have h0 := Real.smoothTransition.nonneg (5 * (τ - s) / (t - s) - 4)
        have h1 : Real.smoothTransition (5 * (τ - s) / (t - s) - 4) < 1 :=
          Real.smoothTransition.lt_one_of_lt_one (by
            have := (hvge τ (19 / 4)).2 (by linarith)
            linarith)
        exact ⟨by nlinarith, by nlinarith⟩)
      (fun τ hτ => hTpos _ _ 4 τ hf₂lt
        (by
          have := (hvle τ (9 / 2)).2 (by linarith [hτ.1])
          linarith)
        (by
          have := (hvge τ (19 / 4)).2 (by linarith [hτ.2])
          linarith))
  simp only [sub_zero] at hA₁c hA₁d'
  -- where the end pieces stall
  have hA₁one : ∀ τ, 1 ≤ 5 * (τ - s) / (t - s) → A₁ τ = s₁ := by
    intro τ hτ
    obtain ⟨hmem, heq⟩ := hA₁c τ (by have := (hvle τ 1).1 hτ; linarith)
    rw [Real.smoothTransition.one_of_one_le hτ, mul_one, add_sub_cancel] at heq
    exact hmono₁.injOn hmem (right_mem_Icc.2 hs.le) heq
  have hA₃four : ∀ τ, 5 * (τ - s) / (t - s) ≤ 4 → A₃ τ = t₁ := by
    intro τ hτ
    obtain ⟨hmem, heq⟩ := hA₃c τ (by have := (hvge τ 4).1 hτ; linarith)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero] at heq
    exact hmono₂.injOn hmem (left_mem_Icc.2 ht.le) heq
  have hda : ∀ τ, deriv (fun τ => A₁ τ + ((t₁ - s₁) *
      Real.smoothTransition (5 * (τ - s) / (t - s) - 2)) + (A₃ τ - t₁)) τ =
      deriv A₁ τ + (t₁ - s₁) * (deriv Real.smoothTransition (5 * (τ - s) / (t - s) - 2) *
        (5 / (t - s))) + deriv A₃ τ := by
    intro τ
    have h1 := ((hA₁.differentiable (by simp)) τ).hasDerivAt
    have h2 := hTderiv 0 (t₁ - s₁) 2 τ
    have h3 := (((hA₃.differentiable (by simp)) τ).hasDerivAt).sub_const t₁
    simp only [zero_add] at h2
    exact ((h1.add h2).add h3).deriv
  refine ⟨fun τ => A₁ τ + ((t₁ - s₁) * Real.smoothTransition (5 * (τ - s) / (t - s) - 2)) +
    (A₃ τ - t₁), (hA₁.add (contDiff_const.mul (hSsmooth.comp (hvsmooth 2)))).add
      (hA₃.sub contDiff_const), fun τ τ' h => ?_, ⟨min (s' - s) (t - t'), lt_min (by linarith)
      (by linarith), fun τ hτ => ?_, fun τ hτ => ?_⟩, fun τ h1 h2 => ?_, fun τ h1 h2 => ?_,
    fun τ h1 h2 => ?_, fun τ _ hτ => ?_⟩
  · have h2 := hTmono 0 (t₁ - s₁) 2 (by linarith) h
    simp only [zero_add] at h2
    exact add_le_add (add_le_add (hA₁m h) h2) (sub_le_sub_right (hA₃m h) t₁)
  · have hτs' : τ < s' := by linarith [min_le_left (s' - s) (t - t')]
    have hv : 5 * (τ - s) / (t - s) ≤ 1 / 4 := (hvge τ (1 / 4)).2 (by linarith)
    show A₁ τ + _ + (A₃ τ - t₁) = τ
    rw [hA₁id τ hτs'.le, hA₃four τ (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · have hτt' : t' < τ := by linarith [min_le_right (s' - s) (t - t')]
    have hv : 19 / 4 ≤ 5 * (τ - s) / (t - s) := (hvle τ (19 / 4)).2 (by linarith)
    show A₁ τ + _ + (A₃ τ - t₁) = τ
    rw [hA₃id τ hτt'.le, hA₁one τ (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · have h := hA₁c τ (by have := (hvle τ (1 / 4)).1 h1; linarith)
    have ha : A₁ τ + (t₁ - s₁) * Real.smoothTransition (5 * (τ - s) / (t - s) - 2) +
        (A₃ τ - t₁) = A₁ τ := by
      rw [hA₃four τ (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    beta_reduce
    rw [ha]
    exact h
  · show A₁ τ + _ + (A₃ τ - t₁) = _
    rw [hA₁one τ h1, hA₃four τ h2]
    ring
  · have h := hA₃c τ (by have := (hvge τ (19 / 4)).1 h2; linarith)
    have ha : A₁ τ + (t₁ - s₁) * Real.smoothTransition (5 * (τ - s) / (t - s) - 2) +
        (A₃ τ - t₁) = A₃ τ := by
      rw [hA₁one τ (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    beta_reduce
    rw [ha]
    exact h
  · rw [hda τ] at hτ
    have hn₁ : 0 ≤ deriv A₁ τ := hA₁m.deriv_nonneg
    have hn₃ : 0 ≤ deriv A₃ τ := hA₃m.deriv_nonneg
    have hn₂ : 0 ≤ (t₁ - s₁) * (deriv Real.smoothTransition (5 * (τ - s) / (t - s) - 2) *
        (5 / (t - s))) :=
      mul_nonneg (by linarith) (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
        (div_pos (by norm_num) hD).le)
    have hz₁ : deriv A₁ τ = 0 := by linarith
    have hz₃ : deriv A₃ τ = 0 := by linarith
    have hz₂ : (t₁ - s₁) * (deriv Real.smoothTransition (5 * (τ - s) / (t - s) - 2) *
        (5 / (t - s))) = 0 := by linarith
    -- the first end piece has stopped
    have hv₁ : 1 ≤ 5 * (τ - s) / (t - s) := by
      by_contra hlt
      rw [not_le] at hlt
      have hτ₁ : s + (t - s) / 10 < τ := by
        by_contra hle
        exact (hA₁d τ (not_lt.1 hle)).ne' hz₁
      have hpos : 0 < 5 * (τ - s) / (t - s) - 0 := by
        have := (hvle τ (1 / 2)).2 (by linarith)
        linarith
      have h := hA₁d' τ (by linarith) (by
        have h' := hTpos (f₁ s) (f₁ s₁ - f₁ s) 0 τ hf₁lt hpos (by linarith)
        simpa only [sub_zero] using h')
      exact h.ne' hz₁
    -- the second end piece has not started
    have hv₃ : 5 * (τ - s) / (t - s) ≤ 4 := by
      by_contra hlt
      rw [not_le] at hlt
      have hτ₀ : τ < s + 9 * (t - s) / 10 := by
        by_contra hle
        exact (hA₃d τ (not_lt.1 hle)).ne' hz₃
      have hlt1 : 5 * (τ - s) / (t - s) - 4 < 1 := by
        have := (hvge τ (9 / 2)).2 (by linarith)
        linarith
      exact (hA₃d' τ (by linarith) (hTpos (f₂ t₁) (f₂ t - f₂ t₁) 4 τ hf₂lt (by linarith)
        hlt1)).ne' hz₃
    -- the chord is not being drawn
    by_cases h2 : 5 * (τ - s) / (t - s) ≤ 2
    · exact Or.inl ⟨hv₁, h2⟩
    · by_cases h3 : 3 ≤ 5 * (τ - s) / (t - s)
      · exact Or.inr ⟨h3, hv₃⟩
      · exfalso
        rw [not_le] at h2 h3
        have h := Real.deriv_smoothTransition_pos (t := 5 * (τ - s) / (t - s) - 2) (by linarith)
          (by linarith)
        have : 0 < (t₁ - s₁) * (deriv Real.smoothTransition (5 * (τ - s) / (t - s) - 2) *
            (5 / (t - s))) :=
          mul_pos (by linarith) (mul_pos h (div_pos (by norm_num) hD))
        exact this.ne' hz₂

end BridgeArc

end Knot
