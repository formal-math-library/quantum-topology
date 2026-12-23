/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Time

/-!
# Parts of surfaces between two times

A surface that is the cylinder over a link near the time `a`, and the cylinder over another link
near the time `b`, is a link cobordism from the first link to the second one between these times.
It is unique up to isotopy, and parts that follow each other are stacked.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsPart A a b Y`: the link cobordism `Y` is the part of the surface
  `A` from the time `a` to the time `b`.

## Main results

* `FurtherTheorems.TangleCobordism.IsPart.isotopicB`: parts are unique up to isotopy.
* `FurtherTheorems.TangleCobordism.IsPart.stack`: the stack of a part and the next one is a part.
* `FurtherTheorems.TangleCobordism.exists_isPart`: there is a part.
-/

open Set
open scoped ContDiff Manifold Topology

namespace FurtherTheorems.TangleCobordism

open Knot (IsPositiveChart Link LinkCobordism timeAffineDiffeo)

variable {n₀ n₁ n₂ : ℕ} {L₀ : Link 𝓘(ℝ, R3) R3 n₀} {L₁ : Link 𝓘(ℝ, R3) R3 n₁}
  {L₂ : Link 𝓘(ℝ, R3) R3 n₂} {A : Surface (R3 × ℝ)} {a b c : ℝ}

/-- The link cobordism `Y` is the part of the surface `A` from the time `a` to the time `b`, with
the time changed by an increasing function. -/
def IsPart (A : Surface (R3 × ℝ)) (a b : ℝ) (Y : LinkCobordism L₀ L₁) : Prop :=
  ∃ (Ψ : (R3 × ℝ) ≃ₘ⟮𝓘(ℝ, R3 × ℝ), 𝓘(ℝ, R3 × ℝ)⟯ (R3 × ℝ)) (θ : ℝ → ℝ) (U : Set ℝ),
    (∀ p, Ψ p = (p.1, θ p.2)) ∧ (∀ t, 0 < deriv θ t) ∧ θ a = 0 ∧ θ b = 1 ∧ IsOpen U ∧
      Icc 0 1 ⊆ U ∧ AgreeOn (Prod.snd ⁻¹' U) (push Ψ A) (ofCobordism Y)

/-- Parts are unique up to isotopy. -/
theorem IsPart.isotopicB {Y Y' : LinkCobordism L₀ L₁} (h : IsPart A a b Y) (h' : IsPart A a b Y') :
    Y.IsotopicB Y' := by
  obtain ⟨Ψ, θ, U, hΨ, hθ, ha, hb, hU, hUI, hA⟩ := h
  obtain ⟨Ψ', θ', U', hΨ', hθ', ha', hb', hU', hUI', hA'⟩ := h'
  obtain ⟨ε, hε, hY⟩ := exists_agreeOn_bottom Y
  obtain ⟨ε', hε', hY'⟩ := exists_agreeOn_bottom Y'
  obtain ⟨δ, hδ, hZ⟩ := exists_agreeOn_top Y
  obtain ⟨δ', hδ', hZ'⟩ := exists_agreeOn_top Y'
  obtain ⟨σ, hσ, hσ', hσθ, hθσ⟩ := exists_symm_eq hΨ hθ
  have hΘ : ∀ p, (Ψ.symm.trans Ψ') p = (p.1, θ' (σ p.2)) := fun p => by
    rw [Diffeomorph.coe_trans, Function.comp, hσ, hΨ']
  have hΘ' : ∀ t, 0 < deriv (fun t => θ' (σ t)) t := fun t => by
    have h := (differentiableAt_of_deriv_ne_zero (hθ' (σ t)).ne').hasDerivAt.comp t
      (differentiableAt_of_deriv_ne_zero (hσ' t).ne').hasDerivAt
    exact h.deriv.symm ▸ mul_pos (hθ' _) (hσ' t)
  have h0 : θ' (σ 0) = 0 := by rw [← ha, hσθ, ha', ha]
  have h1 : θ' (σ 1) = 1 := by rw [← hb, hσθ, hb', hb]
  have hm := strictMono_of_deriv_pos hΘ'
  have hstill : ∀ {n : ℕ} {L : Link 𝓘(ℝ, R3) R3 n} {J : Set ℝ},
      AgreeOn (Prod.snd ⁻¹' J) (ofCobordism Y) (cylinderOver L) →
      AgreeOn ((Ψ.symm.trans Ψ').symm ⁻¹' (Prod.snd ⁻¹' J)) (push (Ψ.symm.trans Ψ') (ofCobordism Y))
        (cylinderOver L) := fun h =>
    h.push.trans ((agreeOn_push_cylinder hΘ hΘ' _).mono (subset_univ _))
  refine isotopicB_of_push hΘ hΘ' h0 h1 (.of_forall_exists isOpen_univ fun p _ => ?_)
  have hp := apply_symm_snd (θ := fun t => θ' (σ t)) hΘ p
  have hc : Continuous (Ψ.symm.trans Ψ').symm := (Ψ.symm.trans Ψ').symm.continuous
  rcases lt_or_ge p.2 0 with hp0 | hp0
  · have h2 : ((Ψ.symm.trans Ψ').symm p).2 < 0 := by
      rw [← hm.lt_iff_lt]
      show θ' (σ _) < θ' (σ 0)
      rwa [hp, h0]
    exact ⟨_, ((isOpen_Iio.preimage continuous_snd).preimage hc).inter
      (isOpen_Iio.preimage continuous_snd), ⟨h2.trans hε, hp0.trans hε'⟩,
      ((hstill hY).mono inter_subset_left).trans (hY'.symm.mono inter_subset_right)⟩
  rcases lt_or_ge 1 p.2 with hp1 | hp1
  · have h2 : 1 < ((Ψ.symm.trans Ψ').symm p).2 := by
      rw [← hm.lt_iff_lt]
      show θ' (σ 1) < θ' (σ _)
      rwa [hp, h1]
    exact ⟨_, ((isOpen_Ioi.preimage continuous_snd).preimage hc).inter
      (isOpen_Ioi.preimage continuous_snd), ⟨(sub_lt_self 1 hδ).trans h2,
        (sub_lt_self 1 hδ').trans hp1⟩,
      ((hstill hZ).mono inter_subset_left).trans (hZ'.symm.mono inter_subset_right)⟩
  · have h2 : ((Ψ.symm.trans Ψ').symm p).2 ∈ Icc (0 : ℝ) 1 := by
      refine ⟨hm.le_iff_le.1 ?_, hm.le_iff_le.1 ?_⟩
      · show θ' (σ 0) ≤ θ' (σ _)
        rwa [hp, h0]
      · show θ' (σ _) ≤ θ' (σ 1)
        rwa [hp, h1]
    exact ⟨_, ((hU.preimage continuous_snd).preimage hc).inter (hU'.preimage continuous_snd),
      ⟨hUI h2, hUI' ⟨hp0, hp1⟩⟩, ((hA.push_of_eqOn fun q _ => by
        rw [Diffeomorph.coe_trans, Function.comp, Ψ.symm_apply_apply]).mono inter_subset_left).trans
          (hA'.mono inter_subset_right)⟩

/-- Near the time at which a part ends the surface is the cylinder over a link. -/
theorem IsPart.exists_agreeOn_right {Y : LinkCobordism L₀ L₁} (h : IsPart A a b Y) :
    ∃ J, IsOpen J ∧ b ∈ J ∧ AgreeOn (Prod.snd ⁻¹' J) A (cylinderOver L₁) := by
  obtain ⟨Ψ, θ, U, hΨ, hθ, -, hb, hU, hUI, hA⟩ := h
  obtain ⟨ε, hε, hY⟩ := exists_agreeOn_top Y
  obtain ⟨σ, hσ, hσ', hσθ, hθσ⟩ := exists_symm_eq hΨ hθ
  refine ⟨θ ⁻¹' (U ∩ Ioi (1 - ε)),
    (hU.inter isOpen_Ioi).preimage (contDiff_of_forall_eq hΨ).continuous,
    ⟨hb ▸ hUI ⟨zero_le_one, le_rfl⟩, hb ▸ sub_lt_self 1 hε⟩, ?_⟩
  have h1 : AgreeOn (Prod.snd ⁻¹' (U ∩ Ioi (1 - ε))) (push Ψ A) (cylinderOver L₁) :=
    (hA.mono fun p hp => hp.1).trans (hY.mono fun p hp => hp.2)
  have h2 := h1.push (Ψ := Ψ.symm)
  rw [push_symm_push] at h2
  exact (h2.trans ((agreeOn_push_cylinder hσ hσ' L₁).mono (subset_univ _))).mono fun p hp => by
    show (Ψ p).2 ∈ U ∩ Ioi (1 - ε)
    rw [hΨ]
    exact hp

/-- The stack of a part and the part that follows is a part. -/
theorem IsPart.stack {Y : LinkCobordism L₀ L₁} {Z : LinkCobordism L₁ L₂} (hY : IsPart A a b Y)
    (hZ : IsPart A b c Z) : IsPart A a c (Y.stack Z) := by
  obtain ⟨J, hJ, hbJ, hAJ⟩ := hY.exists_agreeOn_right
  obtain ⟨Ψ₁, θ₁, U₁, hΨ₁, hθ₁, ha₁, hb₁, hU₁, hUI₁, hA₁⟩ := hY
  obtain ⟨Ψ₂, θ₂, U₂, hΨ₂, hθ₂, hb₂, hc₂, hU₂, hUI₂, hA₂⟩ := hZ
  obtain ⟨δ, hδ, hl, hm, hr⟩ := exists_agreeOn_stack Y Z
  have hm₁ := strictMono_of_deriv_pos hθ₁
  have hm₂ := strictMono_of_deriv_pos hθ₂
  have hab : a < b := hm₁.lt_iff_lt.1 (by rw [ha₁, hb₁]; exact one_pos)
  have hbc : b < c := hm₂.lt_iff_lt.1 (by rw [hb₂, hc₂]; exact one_pos)
  have hc₁ := contDiff_of_forall_eq hΨ₁
  have hc₂' := contDiff_of_forall_eq hΨ₂
  -- a short interval around `b`
  obtain ⟨η, hη, hη1, hη2, hη3, hη4, hη5⟩ : ∃ η > 0, a < b - η ∧ b + η < c ∧
      Icc (b - η) (b + η) ⊆ J ∧ 1 - 2 * δ < θ₁ (b - η) ∧ θ₂ (b + η) < 2 * δ := by
    obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 ((((hJ.inter isOpen_Ioo).inter
      (isOpen_Ioi.preimage hc₁.continuous)).inter (isOpen_Iio.preimage hc₂'.continuous))) b
      ⟨⟨⟨hbJ, hab, hbc⟩, show 1 - 2 * δ < θ₁ b by rw [hb₁]; linarith⟩,
        show θ₂ b < 2 * δ by rw [hb₂]; linarith⟩
    have h1 : ∀ t ∈ Icc (b - r / 2) (b + r / 2), t ∈ Metric.ball b r := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have h2 := hrJ (h1 (b - r / 2) ⟨le_rfl, by linarith⟩)
    have h3 := hrJ (h1 (b + r / 2) ⟨by linarith, le_rfl⟩)
    exact ⟨r / 2, by linarith, h2.1.1.2.1, h3.1.1.2.2, fun t ht => (hrJ (h1 t ht)).1.1.1, h2.1.2,
      h3.2⟩
  -- the time of the stack
  have hd₁ : ∀ t, 0 < deriv (fun t => θ₁ t / 2) t := fun t => by
    rw [deriv_div_const]
    exact half_pos (hθ₁ t)
  have hd₂ : ∀ t, 0 < deriv (fun t => (θ₂ t + 1) / 2) t := fun t => by
    rw [deriv_div_const, deriv_add_const]
    exact half_pos (hθ₂ t)
  have hs₁ : Function.Surjective θ₁ := fun t => ⟨_, apply_symm_snd hΨ₁ (0, t)⟩
  have hs₂ : Function.Surjective θ₂ := fun t => ⟨_, apply_symm_snd hΨ₂ (0, t)⟩
  have hb1 : θ₁ (b - η) < 1 := hb₁ ▸ hm₁ (by linarith)
  have hb2 : 0 < θ₂ (b + η) := hb₂ ▸ hm₂ (by linarith)
  obtain ⟨θ, hθ, hθ', hθs, hθa, hθc⟩ := exists_glue_of_lt (hc₁.div_const 2)
    ((hc₂'.add contDiff_const).div_const 2) hd₁ hd₂
    (fun t => (hs₁ (2 * t)).imp fun s hs => by simp only [hs]; ring)
    (fun t => (hs₂ (2 * t - 1)).imp fun s hs => by simp only [hs]; ring)
    (show b - η < b + η by linarith) (by linarith)
  obtain ⟨Ψ, hΨ⟩ := exists_timeMap hθ hθ' hθs
  have hmono := strictMono_of_deriv_pos hθ'
  obtain ⟨δ₁, hδ₁, hδU₁⟩ := Metric.isOpen_iff.1 hU₁ 0 (hUI₁ ⟨le_rfl, zero_le_one⟩)
  obtain ⟨δ₂, hδ₂, hδU₂⟩ := Metric.isOpen_iff.1 hU₂ 1 (hUI₂ ⟨zero_le_one, le_rfl⟩)
  refine ⟨Ψ, θ, Ioo (-(δ₁ / 2)) (1 + δ₂ / 2), hΨ, hθ', ?_, ?_, isOpen_Ioo, fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    .of_forall_exists (isOpen_Ioo.preimage continuous_snd) fun p hp => ?_⟩
  · rw [hθa a hη1.le, ha₁, zero_div]
  · rw [hθc c hη2.le, hc₂]
    norm_num
  have hps := apply_symm_snd hΨ p
  rcases lt_or_ge (Ψ.symm p).2 (b - η) with h1 | h1
  · have h2 := hm₁ h1
    rw [hθa _ h1.le] at hps
    have h3 : 2 * p.2 + 0 ∈ U₁ := by
      rcases lt_or_ge p.2 0 with h3 | h3
      · refine hδU₁ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hp.1]
      · exact hUI₁ ⟨by linarith, by linarith⟩
    refine ⟨_, (((hU₁.inter (isOpen_Iio (a := θ₁ (b - η)))).preimage continuous_snd).preimage
      (timeAffineDiffeo 2 0 two_ne_zero).symm.symm.continuous).inter
      (isOpen_Iio.preimage continuous_snd), ⟨⟨h3, ?_⟩, ?_⟩, (((hA₁.mono fun p hp =>
        hp.1).push_of_eqOn fun q hq => ?_).symm.mono inter_subset_left).trans
          (hl.symm.mono inter_subset_right)⟩
    · show 2 * p.2 + 0 < θ₁ (b - η)
      linarith
    · show p.2 < 1 / 2
      linarith
    · have h4 : q.2 < b - η := hm₁.lt_iff_lt.1 (by have h5 := hq.2; rwa [hΨ₁] at h5)
      rw [hΨ₁, hΨ, hθa _ h4.le]
      exact Prod.ext rfl (by show (θ₁ q.2 - 0) / 2 = _; rw [sub_zero])
  rcases lt_or_ge (b + η) (Ψ.symm p).2 with h2 | h2
  · have h3 := hm₂ h2
    rw [hθc _ h2.le] at hps
    have h4 : 2 * p.2 + -1 ∈ U₂ := by
      rcases lt_or_ge 1 p.2 with h4 | h4
      · refine hδU₂ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hp.2]
      · exact hUI₂ ⟨by linarith, by linarith⟩
    refine ⟨_, (((hU₂.inter (isOpen_Ioi (a := θ₂ (b + η)))).preimage continuous_snd).preimage
      (timeAffineDiffeo 2 (-1) two_ne_zero).symm.symm.continuous).inter
      (isOpen_Ioi.preimage continuous_snd), ⟨⟨h4, ?_⟩, ?_⟩, (((hA₂.mono fun p hp =>
        hp.1).push_of_eqOn fun q hq => ?_).symm.mono inter_subset_left).trans
          (hr.symm.mono inter_subset_right)⟩
    · show θ₂ (b + η) < 2 * p.2 + -1
      linarith
    · show 1 / 2 < p.2
      linarith
    · have h5 : b + η < q.2 := hm₂.lt_iff_lt.1 (by have h6 := hq.2; rwa [hΨ₂] at h6)
      rw [hΨ₂, hΨ, hθc _ h5.le]
      exact Prod.ext rfl (by show (θ₂ q.2 - -1) / 2 = _; rw [sub_neg_eq_add])
  · refine ⟨_, ((hJ.preimage continuous_snd).preimage Ψ.symm.continuous).inter
      (isOpen_Ioo.preimage continuous_snd), ⟨hη3 ⟨h1, h2⟩, ?_, ?_⟩,
      ((hAJ.push.trans ((agreeOn_push_cylinder hΨ hθ' L₁).mono (subset_univ _))).mono
        inter_subset_left).trans (hm.symm.mono inter_subset_right)⟩
    · have h3 := hmono.monotone h1
      rw [hps, hθa _ le_rfl] at h3
      linarith
    · have h3 := hmono.monotone h2
      rw [hps, hθc _ le_rfl] at h3
      linarith

/-- Where a surface is the cylinder over a link up to a time, a part may begin at any earlier
time. -/
theorem IsPart.change_left {Y : LinkCobordism L₀ L₁} (h : IsPart A a b Y) {a' u : ℝ}
    (hA : AgreeOn (Prod.snd ⁻¹' Iio u) A (cylinderOver L₀)) (hau : a < u) (hau' : a' < u)
    (hab' : a' < b) : IsPart A a' b Y := by
  obtain ⟨Ψ, θ, U, hΨ, hθ, ha, hb, hU, hUI, hY⟩ := h
  have hm := strictMono_of_deriv_pos hθ
  have hab : a < b := hm.lt_iff_lt.1 (by rw [ha, hb]; exact one_pos)
  obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt (lt_min hau hab) (lt_min hau' hab'))
  obtain ⟨hav, hav'⟩ := max_lt_iff.1 hv1
  obtain ⟨hvu, hvb⟩ := lt_min_iff.1 hv2
  have hd : ∀ t, 0 < deriv (fun t => t - a') t := fun t => by
    rw [deriv_sub_const, deriv_id'']
    exact one_pos
  obtain ⟨τ, hτ, hτ', hτs, hτa, hτv⟩ := exists_glue_of_lt (contDiff_id.sub contDiff_const)
    (contDiff_of_forall_eq hΨ) hd hθ (fun t => ⟨t + a', add_sub_cancel_right t a'⟩)
    (fun t => ⟨_, apply_symm_snd hΨ (0, t)⟩) hav' (by
      show a' - a' < θ v
      rw [sub_self, ← ha]
      exact hm hav)
  obtain ⟨Φ, hΦ⟩ := exists_timeMap hτ hτ' hτs
  refine ⟨Φ, τ, U, hΦ, hτ', ?_, ?_, hU, hUI,
    .of_forall_exists (hU.preimage continuous_snd) fun p hp => ?_⟩
  · rw [hτa a' le_rfl]
    exact sub_self a'
  · rw [hτv b hvb.le, hb]
  have hps := apply_symm_snd hΦ p
  rcases lt_or_ge v (Φ.symm p).2 with h1 | h1
  · refine ⟨_, ((isOpen_Ioi.preimage continuous_snd).preimage Φ.symm.continuous).inter
      (hU.preimage continuous_snd), ⟨h1, hp⟩, AgreeOn.trans (AgreeOn.mono ?_ inter_subset_left)
        (hY.mono inter_subset_right)⟩
    refine AgreeOn.push_of_eqOn (Ψ := Diffeomorph.refl _ _ _) ?_ fun q hq => ?_
    · rw [push_refl]
      exact .refl _ _
    · rw [hΦ, hΨ, hτv _ (le_of_lt hq)]
      rfl
  · have h2 : p.2 < θ u := by
      rw [← hps]
      exact ((strictMono_of_deriv_pos hτ').monotone h1).trans_lt ((hτv v le_rfl).trans_lt (hm hvu))
    have h3 : AgreeOn (Ψ.symm ⁻¹' (Prod.snd ⁻¹' Iio u)) (cylinderOver L₀) (push Ψ A) :=
      (hA.push.trans ((agreeOn_push_cylinder hΨ hθ L₀).mono (subset_univ _))).symm
    refine ⟨_, ((isOpen_Iio.preimage continuous_snd).preimage Φ.symm.continuous).inter
      ((hU.inter isOpen_Iio).preimage continuous_snd), ⟨h1.trans_lt hvu, hp, h2⟩,
      ((hA.push.trans ((agreeOn_push_cylinder hΦ hτ' L₀).mono (subset_univ _))).mono
        inter_subset_left).trans ((h3.mono fun q hq => hm.lt_iff_lt.1 ?_).trans
          (hY.mono fun q hq => hq.2.1))⟩
    exact (apply_symm_snd hΨ q).trans_lt hq.2.2

/-- Between two times near which it is the cylinder over a link, a surface has a part. -/
theorem exists_isPart (hab : a < b)
    (hch : ∀ p ∈ A.1, ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ p ∈ φ '' V)
    (hc : IsCompact (A.1 ∩ Prod.snd ⁻¹' Icc a b)) {I J : Set ℝ} (hI : I ∈ 𝓝 a) (hJ : J ∈ 𝓝 b)
    (h₀ : AgreeOn (Prod.snd ⁻¹' I) A (cylinderOver L₀))
    (h₁ : AgreeOn (Prod.snd ⁻¹' J) A (cylinderOver L₁)) :
    ∃ Y : LinkCobordism L₀ L₁, IsPart A a b Y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ Y.carrier ↔ (x, (b - a) * t + a) ∈ A.1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  let T := (timeAffineDiffeo (F := R3) (b - a) a hba.ne').symm
  have hT : ∀ p, T p = (p.1, (p.2 - a) / (b - a)) := fun _ => rfl
  have hT' : ∀ p, T.symm p = (p.1, (b - a) * p.2 + a) := fun _ => rfl
  have hd : ∀ t, 0 < deriv (fun t => (t - a) / (b - a)) t := fun t => by
    rw [deriv_div_const, deriv_sub_const, deriv_id'']
    exact one_div_pos.2 hba
  have hcont : Continuous fun t => (b - a) * t + a := by fun_prop
  have e0 : (b - a) * 0 + a = a := by ring
  have e1 : (b - a) * 1 + a = b := by ring
  obtain ⟨η₀, hη₀, hI'⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds (x := 0)
    (e0 ▸ hI))
  obtain ⟨η₁, hη₁, hJ'⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds (x := 1)
    (e1 ▸ hJ))
  rw [Real.ball_eq_Ioo] at hI' hJ'
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min (lt_min hη₀ hη₁) (one_half_pos (α := ℝ)))
  obtain ⟨hη2, hη3⟩ := lt_min_iff.1 hη'
  obtain ⟨hη4, hη5⟩ := lt_min_iff.1 hη2
  have hcyl : ∀ {n : ℕ} {L : Link 𝓘(ℝ, R3) R3 n} {K : Set ℝ},
      AgreeOn (Prod.snd ⁻¹' K) A (cylinderOver L) →
      AgreeOn (T.symm ⁻¹' (Prod.snd ⁻¹' K)) (cylinderOver L) (push T A) := fun h =>
    (h.push.trans ((agreeOn_push_cylinder hT hd _).mono (subset_univ _))).symm
  obtain ⟨B, hB1, hB2, -⟩ := exists_glue (U := Prod.snd ⁻¹' Iio η) (U' := Prod.snd ⁻¹' Ioi (-η))
    (isOpen_Iio.preimage continuous_snd) (isOpen_Ioi.preimage continuous_snd)
    ((hcyl h₀).mono fun p ⟨(h1 : p.2 < η), (h2 : -η < p.2)⟩ => hI' ⟨by linarith, by linarith⟩)
  have hB3 : AgreeOn (Prod.snd ⁻¹' Ioi (1 - η) ∩ Prod.snd ⁻¹' Iio (1 + η)) (cylinderOver L₁) B := by
    refine ((hcyl h₁).mono fun p hp => hJ' ?_).trans (hB2.symm.mono fun p hp => ?_)
    · exact ⟨(by linarith : 1 - η₁ < 1 - η).trans hp.1, LT.lt.trans hp.2 (by linarith)⟩
    · exact (by linarith : -η < 1 - η).trans hp.1
  obtain ⟨C, hC1, hC2, -⟩ := exists_glue (isOpen_Ioi.preimage continuous_snd)
    (isOpen_Iio.preimage continuous_snd) hB3
  have hC3 : AgreeOn (Prod.snd ⁻¹' Iio η) C (cylinderOver L₀) :=
    (hC2.mono fun p (hp : p.2 < η) => hp.trans (by linarith)).trans hB1
  have hC4 : AgreeOn (Prod.snd ⁻¹' Ioo (-η) (1 + η)) C (push T A) :=
    (hC2.mono fun p hp => hp.2).trans (hB2.mono fun p hp => hp.1)
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-η) (1 + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ C.1 ↔ (x, (b - a) * t + a) ∈ A.1 := fun t ht x =>
    (hC4.mem_iff (x, t) (hsub ht)).trans (mem_push_iff T)
  have hCc : IsCompact (C.1 ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
    have h : C.1 ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = T '' (A.1 ∩ Prod.snd ⁻¹' Icc a b) := by
      ext p
      refine ⟨fun ⟨h1, h2⟩ =>
        ⟨T.symm p, ⟨(hmem p.2 h2 p.1).1 h1, ?_, ?_⟩, T.apply_symm_apply p⟩, ?_⟩
      · show a ≤ (b - a) * p.2 + a
        nlinarith [h2.1]
      · show (b - a) * p.2 + a ≤ b
        nlinarith [h2.2]
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
        have h3 : (T q).2 ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.2 h2.1) hba.le, (div_le_one hba).2 (sub_le_sub_right h2.2 a)⟩
        refine ⟨(hmem _ h3 _).2 ?_, h3⟩
        show T.symm (T q) ∈ A.1
        rwa [T.symm_apply_apply]
    exact h ▸ hc.image T.continuous
  have hCh : ∀ p ∈ C.1, ∃ V φ, IsPositiveChart C.1 C.2 V φ ∧ p ∈ φ '' V := fun p hp => by
    rcases lt_or_ge p.2 η with h1 | h1
    · exact hC3.exists_chart (isOpen_Iio.preimage continuous_snd) h1
        ((LinkCobordism.cylinder L₀).exists_chart' p ((hC3.mem_iff p h1).1 hp))
    rcases lt_or_ge (1 - η) p.2 with h2 | h2
    · exact hC1.exists_chart (isOpen_Ioi.preimage continuous_snd) h2
        ((LinkCobordism.cylinder L₁).exists_chart' p ((hC1.mem_iff p h2).1 hp))
    have h3 : p ∈ Prod.snd ⁻¹' Ioo (-η) (1 + η) := ⟨by linarith, by linarith⟩
    exact hC4.exists_chart (isOpen_Ioo.preimage continuous_snd) h3
      (exists_chart_push T hch ((hC4.mem_iff p h3).1 hp))
  obtain ⟨Y, hY⟩ := exists_linkCobordism hCh hCc hη hC3 hC1
  exact ⟨Y, ⟨T, _, Ioo (-η) (1 + η), hT, hd, by simp, div_self hba.ne', isOpen_Ioo, hsub,
    hC4.symm.trans (hY.symm.mono (subset_univ _))⟩, fun t ht x =>
      (hY.mem_iff _ (mem_univ _)).trans (hmem t ht x)⟩

/-- While a surface is the cylinder over a link, its parts are cylinders. -/
theorem isPart_cylinder (hab : a < b) {I : Set ℝ} (hI : IsOpen I) (hab' : Icc a b ⊆ I)
    (h : AgreeOn (Prod.snd ⁻¹' I) A (cylinderOver L₀)) :
    IsPart A a b (LinkCobordism.cylinder L₀) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hd : ∀ t, 0 < deriv (fun t => (t - a) / (b - a)) t := fun t => by
    rw [deriv_div_const, deriv_sub_const, deriv_id'']
    exact one_div_pos.2 hba
  have hc : Continuous fun t => (b - a) * t + a := by fun_prop
  let T := (timeAffineDiffeo (F := R3) (b - a) a hba.ne').symm
  have hT : ∀ p, T p = (p.1, (p.2 - a) / (b - a)) := fun _ => rfl
  have h1 : AgreeOn (T.symm ⁻¹' (Prod.snd ⁻¹' I)) (push T A) (cylinderOver L₀) :=
    h.push.trans ((agreeOn_push_cylinder hT hd L₀).mono (subset_univ _))
  refine ⟨T, fun t => (t - a) / (b - a), _, hT, hd, by simp, div_self hba.ne', hI.preimage hc,
    fun t ht => hab' ⟨?_, ?_⟩, h1⟩
  · nlinarith [ht.1]
  · nlinarith [ht.2]

/-- A link cobordism is a part of its surface. -/
theorem isPart_of_agreeOn {Y : LinkCobordism L₀ L₁} (h : AgreeOn univ (ofCobordism Y) A) :
    IsPart A 0 1 Y := by
  refine ⟨Diffeomorph.refl _ _ _, id, univ, fun _ => rfl, fun t => ?_, rfl, rfl, isOpen_univ,
    subset_univ _, ?_⟩
  · rw [deriv_id]
    exact one_pos
  · rw [push_refl]
    exact h.symm

end FurtherTheorems.TangleCobordism
