/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.Cobordism.TimeChangeNormal
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Cylinder

/-!
# Changes of time

A change of time `(x, t) ↦ (x, θ t)` takes the cylinder over a link to itself, and link cobordisms
that differ by a change of time are isotopic.  The stack of two link cobordisms is the first one up
to the time `1/2`, and the second one from then on, with the times changed.

## Main results

* `FurtherTheorems.TangleCobordism.agreeOn_push_cylinder`: cylinders do not depend on the time.
* `FurtherTheorems.TangleCobordism.isotopicB_of_push`: a change of time is an isotopy.
* `FurtherTheorems.TangleCobordism.exists_agreeOn_stack`: the two parts of a stack.
-/

open Set
open scoped ContDiff Manifold Topology

namespace FurtherTheorems.TangleCobordism

open Knot (IsPositiveChart wedge Link LinkCobordism collarCoframe wedge_collarCoframe_pos
  timeAffineDiffeo timeScale)

variable {n n₀ n₁ n₂ : ℕ} {L₀ : Link 𝓘(ℝ, R3) R3 n₀} {L₁ : Link 𝓘(ℝ, R3) R3 n₁}
  {L₂ : Link 𝓘(ℝ, R3) R3 n₂} {Ψ : (R3 × ℝ) ≃ₘ⟮𝓘(ℝ, R3 × ℝ), 𝓘(ℝ, R3 × ℝ)⟯ (R3 × ℝ)} {θ : ℝ → ℝ}

/-- Two smooth functions with positive derivatives are joined to one, as soon as the second one is
larger at the end of the interval than the first one at its beginning. -/
theorem exists_glue_of_lt {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ t, 0 < deriv f t) (hg' : ∀ t, 0 < deriv g t) (hfs : Function.Surjective f)
    (hgs : Function.Surjective g) {a b : ℝ} (hab : a < b) (hlt : f a < g b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ Function.Surjective h ∧
      (∀ t ≤ a, h t = f t) ∧ ∀ t ≥ b, h t = g t := by
  have hba := sub_pos.2 hab
  set m := (g b - f a) / (2 * (b - a)) with hm
  have hm0 : 0 < m := div_pos (sub_pos.2 hlt) (by positivity)
  have hmb : m * (b - a) = (g b - f a) / 2 := by
    rw [hm]
    field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = (f a + g b) / 2 - m * ((a + b) / 2) := ⟨_, rfl⟩
  obtain ⟨h₁, h₁c, h₁', h₁a, h₁b⟩ := Knot.exists_glue_affine hf hf' hm0 k
    (a := a) (b := (a + b) / 2) (by linarith) (by rw [hk]; linarith)
  have hlb : m * b + k < g b := by
    rw [hk]
    nlinarith
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 ((show ContinuousAt (fun t => m * t + k) b by
    fun_prop).eventually_lt hg.continuous.continuousAt hlb)
  have hδ' : 0 < min (δ / 2) ((b - a) / 2) := by positivity
  have hδ1 := min_le_left (δ / 2) ((b - a) / 2)
  have hδ2 := min_le_right (δ / 2) ((b - a) / 2)
  obtain ⟨h, hc, h', ha, hb⟩ := Knot.exists_glue_of_le h₁c hg h₁' hg'
    (a := b - min (δ / 2) ((b - a) / 2)) (b := b) (by linarith) fun t ht => by
      rw [h₁b t (by linarith [ht.1])]
      refine (hδg ?_).le
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.1]
  have ha' : ∀ t ≤ a, h t = f t := fun t ht => by rw [ha t (by linarith), h₁a t ht]
  refine ⟨h, hc, h', fun y => ?_, ha', hb⟩
  obtain ⟨t₁, ht₁⟩ := hfs y
  obtain ⟨t₂, ht₂⟩ := hgs y
  have h1 : h (min t₁ a) ≤ y := by
    rw [ha' _ (min_le_right _ _), ← ht₁]
    exact (strictMono_of_deriv_pos hf').monotone (min_le_left _ _)
  have h2 : y ≤ h (max t₂ b) := by
    rw [hb _ (le_max_right _ _), ← ht₂]
    exact (strictMono_of_deriv_pos hg').monotone (le_max_left _ _)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (((min_le_right _ _).trans hab.le).trans
    (le_max_right _ _)) hc.continuous.continuousOn ⟨h1, h2⟩
  exact ⟨t, ht⟩

/-- The change of time given by a function. -/
theorem exists_timeMap (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t)
    (hs : Function.Surjective θ) :
    ∃ Ψ : (R3 × ℝ) ≃ₘ⟮𝓘(ℝ, R3 × ℝ), 𝓘(ℝ, R3 × ℝ)⟯ (R3 × ℝ), ∀ p, Ψ p = (p.1, θ p.2) := by
  obtain ⟨e, he, hes⟩ := Knot.exists_equiv_of_deriv_pos hθ hθ' hs
  have hec : ContDiff ℝ ∞ e := by
    rw [show ⇑e = θ from funext he]
    exact hθ
  exact ⟨Knot.timeDiffeo e hec hes, fun p => Prod.ext rfl (he p.2)⟩

/-- The function that changes the time is smooth. -/
theorem contDiff_of_forall_eq (hΨ : ∀ p, Ψ p = (p.1, θ p.2)) : ContDiff ℝ ∞ θ := by
  have h : θ = fun t => (Ψ (0, t)).2 := funext fun t => by rw [hΨ]
  rw [h]
  exact contDiff_snd.comp (Ψ.contMDiff.contDiff.comp (contDiff_const.prodMk contDiff_id))

theorem symm_fst_eq (hΨ : ∀ p, Ψ p = (p.1, θ p.2)) (p : R3 × ℝ) : (Ψ.symm p).1 = p.1 := by
  have h := hΨ (Ψ.symm p)
  rw [Ψ.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

theorem apply_symm_snd (hΨ : ∀ p, Ψ p = (p.1, θ p.2)) (p : R3 × ℝ) : θ (Ψ.symm p).2 = p.2 := by
  have h := hΨ (Ψ.symm p)
  rw [Ψ.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

/-- The inverse of a change of time is one. -/
theorem exists_symm_eq (hΨ : ∀ p, Ψ p = (p.1, θ p.2)) (hθ : ∀ t, 0 < deriv θ t) : ∃ σ : ℝ → ℝ,
    (∀ p, Ψ.symm p = (p.1, σ p.2)) ∧ (∀ t, 0 < deriv σ t) ∧ (∀ t, σ (θ t) = t) ∧
      ∀ t, θ (σ t) = t := by
  have hσ : ∀ p, Ψ.symm p = (p.1, (Ψ.symm (0, p.2)).2) := fun p =>
    Prod.ext (symm_fst_eq hΨ p) ((strictMono_of_deriv_pos hθ).injective
      ((apply_symm_snd hΨ p).trans (apply_symm_snd hΨ (0, p.2)).symm))
  have h1 : ∀ t, θ (Ψ.symm (0, t)).2 = t := fun t => apply_symm_snd hΨ (0, t)
  refine ⟨fun t => (Ψ.symm (0, t)).2, hσ, fun t => ?_,
    fun t => (strictMono_of_deriv_pos hθ).injective (h1 _), h1⟩
  have h2 := ((contDiff_of_forall_eq (θ := fun t => (Ψ.symm (0, t)).2) hσ).differentiable
    (by simp) t).hasDerivAt
  have h3 := (differentiableAt_of_deriv_ne_zero (hθ (Ψ.symm (0, t)).2).ne').hasDerivAt.comp t h2
  rw [show (θ ∘ fun t => (Ψ.symm (0, t)).2) = id from funext h1] at h3
  exact (pos_iff_pos_of_mul_pos ((h3.unique (hasDerivAt_id t)).symm ▸ one_pos)).1 (hθ _)

/-- The cylinder over a link is its own image under a change of time. -/
theorem agreeOn_push_cylinder (hΨ : ∀ p, Ψ p = (p.1, θ p.2)) (hθ : ∀ t, 0 < deriv θ t)
    (L : Link 𝓘(ℝ, R3) R3 n) : AgreeOn univ (push Ψ (cylinderOver L)) (cylinderOver L) := by
  refine agreeOn_cylinder isOpen_univ (fun p _ => ?_) fun i s t _ => ?_
  · rw [mem_push_iff]
    show (Ψ.symm p).1 ∈ L.carrier ↔ _
    rw [symm_fst_eq hΨ]
  · set t' := (Ψ.symm (L i s, t)).2 with ht'
    have e : Ψ (L i s, t') = (L i s, t) := by
      rw [hΨ, ht', apply_symm_snd hΨ]
    have hd : ∀ v, fderiv ℝ Ψ (L i s, t') v = (v.1, deriv θ t' * v.2) := fun v => by
      rw [show ⇑Ψ = fun p => (p.1, θ p.2) from funext hΨ, (Knot.hasFDerivAt_prodMk_fst_comp_snd
        (p := (L i s, t')) (hθ t' |>.ne' |> differentiableAt_of_deriv_ne_zero).hasDerivAt).fderiv]
      rfl
    have h := wedge_push Ψ (cylinderOver L) (L i s, t') (deriv (L i) s, 0) (0, (deriv θ t')⁻¹)
    rw [hd, hd, e] at h
    simp only [mul_zero, mul_inv_cancel₀ (hθ t').ne'] at h
    rw [h]
    have h1 := wedge_collarCoframe_pos (L.deriv_ne_zero i s)
    rw [← L.velocityAt_apply i s] at h1 ⊢
    have h2 : wedge ((cylinderOver L).2 (L i s, t')) (L.velocityAt (L i s), 0) (0, (deriv θ t')⁻¹) =
        (deriv θ t')⁻¹ * wedge (collarCoframe (L.velocityAt (L i s))) (L.velocityAt (L i s), 0)
          (0, 1) := by
      simp only [wedge, LinkCobordism.cylinder, collarCoframe]
      simp
      ring
    rw [h2]
    exact mul_pos (inv_pos.2 (hθ t')) h1

/-- Link cobordisms that differ by a change of time are isotopic. -/
theorem isotopicB_of_push {X Y : LinkCobordism L₀ L₁} (hΨ : ∀ p, Ψ p = (p.1, θ p.2))
    (hθ : ∀ t, 0 < deriv θ t) (h0 : θ 0 = 0) (h1 : θ 1 = 1)
    (h : AgreeOn univ (push Ψ (ofCobordism X)) (ofCobordism Y)) : X.IsotopicB Y := by
  have hm := strictMono_of_deriv_pos hθ
  refine (LinkCobordism.isTimeChange_of_timeMap θ (contDiff_of_forall_eq hΨ) hθ h0 h1 ?_
    fun V φ hφ _ => ?_).isotopicB
  · ext q
    constructor
    · rintro ⟨p, ⟨hp, hp0, hp1⟩, rfl⟩
      refine ⟨(h.mem_iff _ (mem_univ _)).1 ⟨p, hp, hΨ p⟩, ?_, ?_⟩
      · exact h0 ▸ hm.monotone hp0
      · exact h1 ▸ hm.monotone hp1
    · rintro ⟨hq, hq0, hq1⟩
      have h2 := apply_symm_snd hΨ q
      refine ⟨Ψ.symm q, ⟨(mem_push_iff Ψ).1 ((h.mem_iff q (mem_univ q)).2 hq), ?_, ?_⟩, ?_⟩
      · rw [← hm.le_iff_le, h0, h2]
        exact hq0
      · rw [← hm.le_iff_le, h1, h2]
        exact hq1
      · exact (hΨ _).symm.trans (Ψ.apply_symm_apply q)
  · have h2 := (h.chart_iff V _ (mapsTo_univ _ _)).1 (isPositiveChart_push Ψ hφ)
    rwa [show (Ψ ∘ φ) = fun q => ((φ q).1, θ (φ q).2) from funext fun q => hΨ (φ q)] at h2

section Stack

variable {A : Surface (R3 × ℝ)} {I : Set ℝ}

/-- A piece of a link cobordism is the cobordism with its time changed. -/
theorem agreeOn_of_isPieceOn (hI : IsOpen I) {X : LinkCobordism L₀ L₁} {m k : ℝ} (hm : 0 < m)
    (h : Knot.IsPieceOn A.1 A.2 I X m k) :
    AgreeOn (Prod.snd ⁻¹' I) A (push (timeAffineDiffeo m k hm.ne').symm (ofCobordism X)) := by
  have hmem : ∀ p ∈ (Prod.snd ⁻¹' I : Set (R3 × ℝ)),
      p ∈ A.1 ↔ p ∈ (push (timeAffineDiffeo m k hm.ne').symm (ofCobordism X)).1 := fun p hp => by
    rw [mem_push_iff]
    exact (h p.2 hp p.1).1
  refine .of_forall_exists_chart (hI.preimage continuous_snd) hmem fun p hp hpA => ?_
  obtain ⟨V, φ, hφ, q, hq, hqp⟩ := X.exists_chart' _ ((h p.2 hp p.1).1.1 hpA)
  have hc : Continuous fun p : R3 × ℝ => (p.2 - k) / m := by fun_prop
  have hφ' := isPositiveChart_inter_preimage (A := ofCobordism X) hφ (hI.preimage hc)
  have e : (timeAffineDiffeo m k hm.ne').symm (φ q) = p := by
    rw [hqp]
    exact (timeAffineDiffeo m k hm.ne').symm_apply_apply p
  have hqI : ((timeAffineDiffeo m k hm.ne').symm (φ q)).2 ∈ I := by
    rw [e]
    exact hp
  exact ⟨_, _, h.isPositiveChart hI hm hφ' fun q hq => hq.2, isPositiveChart_push _ hφ', q,
    ⟨hq, hqI⟩, e⟩

/-- Up to a time after `1/2` a stack is its first cobordism, from a time before `1/2` on it is its
second one, with the times changed, and in between it is the cylinder over the middle link. -/
theorem exists_agreeOn_stack (Y : LinkCobordism L₀ L₁) (Z : LinkCobordism L₁ L₂) : ∃ δ > 0,
    AgreeOn (Prod.snd ⁻¹' Iio (1 / 2)) (ofCobordism (Y.stack Z))
      (push (timeAffineDiffeo 2 0 two_ne_zero).symm (ofCobordism Y)) ∧
    AgreeOn (Prod.snd ⁻¹' Ioo (1 / 2 - δ) (1 / 2 + δ)) (ofCobordism (Y.stack Z))
      (cylinderOver L₁) ∧
    AgreeOn (Prod.snd ⁻¹' Ioi (1 / 2)) (ofCobordism (Y.stack Z))
      (push (timeAffineDiffeo 2 (-1) two_ne_zero).symm (ofCobordism Z)) := by
  obtain ⟨ε, hε, h⟩ := Y.exists_isCollarOn_top
  obtain ⟨ε', hε', h'⟩ := Z.exists_isCollarOn_bottom
  have hl := LinkCobordism.stack_isPieceOn_left Y Z
  have hr := LinkCobordism.stack_isPieceOn_right Y Z
  have hlt := lt_min hε hε'
  have h1 := min_le_left ε ε'
  have h2 := min_le_right ε ε'
  refine ⟨min ε ε' / 2, by linarith,
    agreeOn_of_isPieceOn isOpen_Iio two_pos (hl.mono Iio_subset_Iic_self),
    agreeOn_of_isCollarOn isOpen_Ioo (((hl.isCollarOn two_ne_zero h).union
      (hr.isCollarOn two_ne_zero h')).mono fun t ht => ?_),
    agreeOn_of_isPieceOn isOpen_Ioi two_pos (hr.mono Ioi_subset_Ici_self)⟩
  rcases le_total t (1 / 2) with h3 | h3
  · exact .inl ⟨h3, show 1 - ε < 2 * t + 0 by linarith [ht.1]⟩
  · exact .inr ⟨h3, show 2 * t + -1 < ε' by linarith [ht.2]⟩

end Stack

end FurtherTheorems.TangleCobordism
