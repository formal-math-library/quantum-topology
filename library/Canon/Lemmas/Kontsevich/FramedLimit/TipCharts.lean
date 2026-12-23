/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.PushFamily

/-!
# Charts of the push-offs at the critical points

All copies `K_u` of a framed Morse knot `K` whose framing is horizontal to first order at the
critical points have the same critical parameters and levels.  Near a critical parameter `s` the
points of `K_u` whose height differs from the critical level by `v ^ 2` have the parameters
`s + v * w u v`, where `w` is a positive function, jointly smooth in `u` and `v`.

## Main results

* `Kontsevich.FramedLimit.IsPushFamily.exists_tipCharts`: the functions `w`.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
    {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

/-- The conditions under which an arc family presents the knots hold at fewer times. -/
theorem isArcData_mono {σ : Fin (c + 1) → ℝ → ℝ} {Λ Λ' : Set ℝ} (hD : IsArcData G σ up ξ Λ)
    (hΛ : Λ' ⊆ Λ) : IsArcData G σ up ξ Λ' :=
  ⟨hD.smooth, hD.contDiff_σ, fun u hu => hD.strictMono u (hΛ hu), fun u hu => hD.last u (hΛ hu),
    fun u hu => hD.crit u (hΛ hu), fun u hu => hD.nondeg u (hΛ hu),
    fun u hu => hD.up_iff u (hΛ hu), fun e u hu => hD.inv_left e u (hΛ hu),
    fun e u hu => hD.inv_mem e u (hΛ hu),
    fun e => (hD.contDiffOn_ξ e).mono fun _ hp => ⟨hΛ hp.1, hp.2⟩⟩

/-- **Charts at the critical points.**  With positive functions `w e`, jointly smooth, the point of
the copy `K_u` with the parameter `s (e + 1) + v * w e u v` has the distance `v ^ 2` from the level
of the critical parameter `s (e + 1)`, on the side of the two edges at this point. -/
theorem IsPushFamily.exists_tipCharts (h : IsPushFamily K G s up ξ δ) :
    ∃ (w : Fin c → ℝ → ℝ → ℝ) (ρ δ₁ : ℝ), 0 < δ₁ ∧ δ₁ ≤ δ ∧
      (∀ e, ContDiff ℝ ∞ (Function.uncurry (w e))) ∧
      (∀ e : Fin c, ρ < s e.succ - s e.castSucc) ∧
      ∀ e, ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₁) δ₁, 0 < w e u v ∧ |v * w e u v| < ρ ∧
        (G u).height 0 (s e.succ + v * w e u v) =
          (G u).height 0 (s e.succ) + (if up e = true then -1 else 1) * v ^ 2 := by
  have hD := h.isArcData
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 h.pos, h.pos⟩
  obtain ⟨ρ, hρ, hρle⟩ := Finite.exists_pos_forall_le
    (f := fun e : Fin c => (s e.succ - s e.castSucc) / 2)
    (fun e => half_pos (sub_pos.2 (hD.castSucc_lt_succ h0 e)))
  have hρlt : ∀ e : Fin c, ρ < s e.succ - s e.castSucc := fun e =>
    (hρle e).trans_lt (half_lt_self (sub_pos.2 (hD.castSucc_lt_succ h0 e)))
  have htipex : ∀ e : Fin c, ∃ (κ : ℝ) (w : ℝ → ℝ → ℝ) (ε δ' : ℝ), (κ = 1 ∨ κ = -1) ∧ 0 < ε ∧
      0 < δ' ∧ ContDiff ℝ ∞ (Function.uncurry w) ∧
      ∀ u ∈ Ioo (0 - ε) (0 + ε), ∀ v ∈ Ioo (-δ') δ', 0 < w u v ∧ |v * w u v| < ρ ∧
        (G u).height 0 (s e.succ + v * w u v) = (G u).height 0 (s e.succ) + κ * v ^ 2 := fun e =>
    ParametricMorse.exists_tipChart (H := fun u x => (G u).height 0 x) hD.smooth.contDiff_height
      (τ := fun _ => s e.succ) contDiff_const
      (Filter.mem_of_superset (Ioo_mem_nhds h0.1 h0.2) fun u hu => hD.deriv_height_succ hu e)
      (hD.nondeg 0 h0 _ (hD.deriv_height_succ h0 e)) hρ
  choose κ w ε δ' hκ hε hδ' hw htip using htipex
  obtain ⟨ε₁, hε₁, hε₁le⟩ := Finite.exists_pos_forall_le hε
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := Finite.exists_pos_forall_le hδ'
  obtain ⟨δ₁, hδ₁, h1, h2, h3⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ δ₁ ≤ ε₁ ∧ δ₁ ≤ δ₂ :=
    ⟨min δ (min ε₁ δ₂), lt_min h.pos (lt_min hε₁ hδ₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have htip' : ∀ e, ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₁) δ₁, 0 < w e u v ∧ |v * w e u v| < ρ ∧
      (G u).height 0 (s e.succ + v * w e u v) = (G u).height 0 (s e.succ) + κ e * v ^ 2 :=
    fun e u hu v hv => htip e u ⟨by linarith [hu.1, hε₁le e], by linarith [hu.2, hε₁le e]⟩ v
      ⟨by linarith [hv.1, hδ₂le e], by linarith [hv.2, hδ₂le e]⟩
  refine ⟨w, ρ, δ₁, hδ₁, h1, hw, hρlt, fun e u hu v hv => ?_⟩
  have hκe : κ e = if up e = true then -1 else 1 := by
    have hv0 : -(δ₁ / 2) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, by linarith⟩
    have h0' : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
    obtain ⟨g1, g2, g3⟩ := htip' e 0 h0' _ hv0
    refine hD.kappa_eq h0 e (hκ e) (v := -(δ₁ / 2)) (by linarith) ?_ g3
    have g4 : -(δ₁ / 2) * w e 0 (-(δ₁ / 2)) < 0 := mul_neg_of_neg_of_pos (by linarith) g1
    exact ⟨by linarith [(abs_lt.1 g2).1, hρlt e], by linarith⟩
  rw [← hκe]
  exact htip' e u hu v hv

end Kontsevich.FramedLimit

end
