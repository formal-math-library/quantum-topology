/-
The scalar equations of the flow with sixteen critical classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Kernel
import Canon.Lemmas.MonopoleFloer.FlatTorusPath

/-!
# The scalar equations of the flow with sixteen critical classes

The components of the one-forms move by `x' = 2 (1 - x²)`, and so does minus the rate of the
spinors.

## Main definition

* `TorusCube.crossForm`: the solution `tanh 2t`.

## Main results

* `TorusCube.eq_const_or_eq_crossForm`: the forms that converge at both ends.
* `TorusCube.eq_const_or_eq_flow`: the spinors that converge at both ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

/-- A solution of a linear equation with scalar coefficient is a positive multiple of its value at
time zero. -/
theorem exists_pos_eq_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → V}
    {c : ℝ → ℝ} (hc : Continuous c) (hx : ∀ t, HasDerivAt x (c t • x t) t) :
    ∃ h : ℝ → ℝ, (∀ t, 0 < h t) ∧ (∀ t, HasDerivAt h (c t * h t) t) ∧ ∀ t, x t = h t • x 0 := by
  have h1 (t : ℝ) : HasDerivAt (fun t => Real.exp (∫ s in (0 : ℝ)..t, c s))
      (c t * Real.exp (∫ s in (0 : ℝ)..t, c s)) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.exp.congr_deriv (mul_comm _ _)
  refine ⟨_, fun t => Real.exp_pos _, h1, fun t => ?_⟩
  have h2 := exists_eq_smul_of_hasDerivAt (fun t => (Real.exp_pos _).ne') h1 hx t
  simpa using h2

/-- **A solution of a linear equation with constant coefficient** which converges at both ends
vanishes. -/
theorem eq_zero_of_hasDerivAt_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → V}
    {c : ℝ} (hc : c ≠ 0) (hx : ∀ t, HasDerivAt x (c • x t) t) (h0 : ∃ v, Tendsto x atBot (𝓝 v))
    (h1 : ∃ v, Tendsto x atTop (𝓝 v)) (t : ℝ) : x t = 0 := by
  have h2 := exists_eq_smul_of_hasDerivAt (h := fun t => Real.exp (c * t))
    (f' := fun _ => c) (fun t => (Real.exp_pos _).ne')
    (fun t => (((hasDerivAt_id t).const_mul c).exp).congr_deriv (by
      simp only [id_eq, mul_one]
      ring)) hx
  have h3 {l : Filter ℝ} [l.NeBot] (hl : Tendsto (fun t => c * t) l atTop)
      (h : ∃ v, Tendsto x l (𝓝 v)) : x t = 0 := by
    obtain ⟨v, h⟩ := h
    rw [h2 t, eq_zero_of_tendsto_smul (Real.tendsto_exp_atTop.comp hl) (h.congr h2), smul_zero]
  rcases hc.lt_or_gt with hc | hc
  · exact h3 (tendsto_id.const_mul_atBot_of_neg hc) h0
  · exact h3 (tendsto_id.const_mul_atTop hc) h1

/-- The function `tanh 2t`. -/
def crossForm (t : ℝ) : ℝ := flowUnstable t ^ 2 - flowStable t ^ 2

/-- The function `tanh 2t` moves by the flow. -/
theorem hasDerivAt_crossForm (t : ℝ) : HasDerivAt crossForm (-(2 * (crossForm t ^ 2 - 1))) t := by
  refine (((hasDerivAt_flowUnstable t).fun_pow 2).fun_sub
    ((hasDerivAt_flowStable t).fun_pow 2)).congr_deriv ?_
  have h := flowUnstable_sq_add t
  rw [crossForm]
  norm_num
  linear_combination (2 * (flowUnstable t ^ 2 + flowStable t ^ 2) + 2) * h

/-- A multiple of the velocity of `tanh 2t` solves the linearised equation. -/
theorem hasDerivAt_crossVelocity (t : ℝ) :
    HasDerivAt (fun t => (flowUnstable t * flowStable t) ^ 2)
      (-(4 * crossForm t * (flowUnstable t * flowStable t) ^ 2)) t := by
  refine (((hasDerivAt_flowUnstable t).fun_mul (hasDerivAt_flowStable t)).fun_pow 2).congr_deriv ?_
  simp only [crossForm]
  norm_num
  ring

/-- The function is smooth. -/
theorem contDiff_crossForm : ContDiff ℝ ∞ crossForm :=
  (contDiff_flowUnstable.pow 2).sub (contDiff_flowStable.pow 2)

/-- The limits of `tanh 2t`. -/
theorem tendsto_crossForm : Tendsto crossForm atBot (𝓝 (-1)) ∧ Tendsto crossForm atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := tendsto_flow_atBot
  obtain ⟨h3, h4⟩ := tendsto_flow_atTop
  have h5 := (h1.pow 2).sub (h2.pow 2)
  have h6 := (h3.pow 2).sub (h4.pow 2)
  norm_num at h5 h6
  exact ⟨h5, h6⟩

/-- The function vanishes at time zero. -/
theorem crossForm_zero : crossForm 0 = 0 := by
  simp [crossForm, flowUnstable, flowStable]

/-- The function grows. -/
theorem monotone_crossForm : Monotone crossForm :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_crossForm t).differentiableAt) fun t => by
    rw [(hasDerivAt_crossForm t).deriv, crossForm, show
      -(2 * ((flowUnstable t ^ 2 - flowStable t ^ 2) ^ 2 - 1)) =
        8 * (flowUnstable t * flowStable t) ^ 2 by
      linear_combination -2 * (flowUnstable t ^ 2 + flowStable t ^ 2 + 1) * flowUnstable_sq_add t]
    positivity

section Form

variable {m : ℝ → ℝ} (hm : ∀ t, HasDerivAt m (-(2 * (m t ^ 2 - 1))) t)
include hm

/-- **The solutions which converge at both ends** are constant or translates of `tanh 2t`. -/
theorem eq_const_or_eq_crossForm {m₀ m₁ : ℝ} (h0 : Tendsto m atBot (𝓝 m₀))
    (h1 : Tendsto m atTop (𝓝 m₁)) :
    (m₁ = m₀ ∧ ∀ t, m t = m₀) ∨
      m₀ = -1 ∧ m₁ = 1 ∧ ∃ τ, ∀ t, m t = crossForm (t + τ) := by
  have hc : Continuous m := continuous_iff_continuousAt.2 fun t => (hm t).continuousAt
  have hmd : Differentiable ℝ m := fun t => (hm t).differentiableAt
  have hl {l : Filter ℝ} {M : ℝ} (hl : l = atBot ∨ l = atTop) (h : Tendsto m l (𝓝 M)) :
      (M - 1) * (M + 1) = 0 := by
    have h2 := eq_zero_of_tendsto_deriv hl hm h (((h.pow 2).sub_const 1).const_mul 2).neg
    linarith
  have hl0 := hl (.inl rfl) h0
  have hl1 := hl (.inr rfl) h1
  have hg (t : ℝ) : HasDerivAt (fun t => 1 - m t ^ 2) ((-4 * m t) • (1 - m t ^ 2)) t :=
    (((hm t).fun_pow 2).const_sub 1).congr_deriv (by norm_num; ring)
  obtain ⟨h, hp, -, hh⟩ := exists_pos_eq_smul (continuous_const.mul hc) hg
  simp only [smul_eq_mul] at hh
  rcases lt_trichotomy (1 - m 0 ^ 2) 0 with hs | hs | hs
  · have ha : StrictAnti m := strictAnti_of_deriv_neg fun t => by
      rw [(hm t).deriv]
      linarith [hh t, mul_neg_of_pos_of_neg (hp t) hs]
    have a0 : m 0 < m₀ :=
      (ha (by norm_num : (-1 : ℝ) < 0)).trans_le (ha.antitone.ge_of_tendsto h0 _)
    have a1 : m₁ < m 0 := (ha.antitone.le_of_tendsto h1 _).trans_lt (ha one_pos)
    rcases mul_eq_zero.1 hl0 with e0 | e0 <;> rcases mul_eq_zero.1 hl1 with e1 | e1 <;> nlinarith
  · have e (t : ℝ) : m t = m 0 := is_const_of_deriv_eq_zero hmd (fun t => by
      rw [(hm t).deriv]
      linarith [hh t, mul_eq_zero_of_right (h t) hs]) t 0
    have e0 : m₀ = m 0 := tendsto_nhds_unique h0 (tendsto_const_nhds.congr fun t => (e t).symm)
    have e1 : m₁ = m 0 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun t => (e t).symm)
    exact .inl ⟨e1.trans e0.symm, fun t => (e t).trans e0.symm⟩
  · have ha : StrictMono m := strictMono_of_deriv_pos fun t => by
      rw [(hm t).deriv]
      linarith [hh t, mul_pos (hp t) hs]
    have a0 : m₀ < m 0 :=
      (ha.monotone.le_of_tendsto h0 _).trans_lt (ha (by norm_num : (-1 : ℝ) < 0))
    have a1 : m 0 < m₁ := (ha one_pos).trans_le (ha.monotone.ge_of_tendsto h1 _)
    obtain ⟨rfl, rfl⟩ : m₀ = -1 ∧ m₁ = 1 := by
      rcases mul_eq_zero.1 hl0 with e0 | e0 <;> rcases mul_eq_zero.1 hl1 with e1 | e1 <;>
        constructor <;> nlinarith
    obtain ⟨τ, hτ⟩ := mem_range_of_exists_le_of_exists_ge hc
      ((h0.eventually_le_const (show (-1 : ℝ) < 0 by norm_num)).exists)
      ((h1.eventually_const_le one_pos).exists)
    refine .inr ⟨rfl, rfl, -τ, fun t => ?_⟩
    have hd (t : ℝ) : HasDerivAt (fun t => m (t + τ) - crossForm t)
        ((-2 * (m (t + τ) + crossForm t)) • (m (t + τ) - crossForm t)) t :=
      (((hm (t + τ)).comp_add_const t τ).sub (hasDerivAt_crossForm t)).congr_deriv (by
        rw [smul_eq_mul]
        ring)
    obtain ⟨k, -, -, hk⟩ := exists_pos_eq_smul (continuous_const.mul
      ((hc.comp (continuous_id.add continuous_const)).add contDiff_crossForm.continuous)) hd
    have h2 := hk (t + -τ)
    rw [zero_add, hτ, crossForm_zero, sub_zero, smul_zero, neg_add_cancel_right] at h2
    exact sub_eq_zero.1 h2

end Form

/-- Conjugation by `i` is an involution. -/
theorem unitI_unitI_mul_mul (q : ℍ[ℝ]) : unitI * (unitI * q * unitI) * unitI = q := by
  rw [show unitI * (unitI * q * unitI) * unitI = unitI * unitI * q * (unitI * unitI) by
    simp only [mul_assoc], unitI_mul_unitI]
  simp

section Spinor

variable {p : ℝ → ℍ[ℝ]} (hp1 : ∀ t, ‖p t‖ = 1) (hp : ∀ t, HasDerivAt p
  (-(unitI * p t * unitI - ⟪p t, unitI * p t * unitI⟫ • p t)) t)
include hp

/-- The parts of a solution in the eigenspaces move by scalar equations. -/
theorem hasDerivAt_add_smul_unitI {s : ℝ} (hs : s * s = 1) (t : ℝ) :
    HasDerivAt (fun t => p t + s • (unitI * p t * unitI))
      ((⟪p t, unitI * p t * unitI⟫ - s) • (p t + s • (unitI * p t * unitI))) t := by
  refine ((hp t).add ((((hp t).const_mul unitI).mul_const unitI).const_smul s)).congr_deriv ?_
  rw [mul_neg, neg_mul, mul_sub, sub_mul, unitI_unitI_mul_mul, mul_smul_comm, smul_mul_assoc]
  match_scalars
  · linear_combination hs
  · ring

include hp1

/-- The rate moves as minus `tanh 2t` does. -/
theorem hasDerivAt_rate (t : ℝ) : HasDerivAt (fun t => -⟪p t, unitI * p t * unitI⟫)
    (-(2 * ((-⟪p t, unitI * p t * unitI⟫) ^ 2 - 1))) t := by
  have h1 : ⟪unitI * p t * unitI, unitI * p t * unitI⟫ = 1 := by
    rw [inner_unitI_mul_mul, unitI_unitI_mul_mul, real_inner_self_eq_norm_sq, hp1, one_pow]
  refine ((hp t).inner ℝ (((hp t).const_mul unitI).mul_const unitI)).neg.congr_deriv ?_
  rw [inner_unitI_mul_mul]
  simp only [inner_neg_right, inner_sub_right, inner_neg_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, h1, real_inner_comm (p t) (unitI * p t * unitI)]
  ring

/-- The rate falls. -/
theorem antitone_rate : Antitone fun t => ⟪p t, unitI * p t * unitI⟫ := by
  have h1 : Monotone fun t => -⟪p t, unitI * p t * unitI⟫ :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_rate hp1 hp t).differentiableAt) fun t => by
      have h2 : (-⟪p t, unitI * p t * unitI⟫) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_neg]
        exact abs_inner_unitI_le (hp1 t)
      rw [(hasDerivAt_rate hp1 hp t).deriv]
      linarith
  exact fun a b hab => neg_le_neg_iff.1 (h1 hab)

/-- **The solutions which converge at both ends** rest in an eigenspace or move from the eigenvalue
one to the eigenvalue minus one. -/
theorem eq_const_or_eq_flow {s₀ s₁ : ℝ} {p₀ p₁ : ℍ[ℝ]} (h0 : Tendsto p atBot (𝓝 p₀))
    (h1 : Tendsto p atTop (𝓝 p₁)) (e0 : unitI * p₀ * unitI = s₀ • p₀)
    (e1 : unitI * p₁ * unitI = s₁ • p₁) :
    (s₁ = s₀ ∧ ∀ t, p t = p₀) ∨ s₀ = 1 ∧ s₁ = -1 ∧
      ∃ τ, ∀ t, p t = flowStable (t + τ) • p₀ + flowUnstable (t + τ) • p₁ := by
  have hl {l : Filter ℝ} {q : ℍ[ℝ]} [l.NeBot] {s : ℝ} (h : Tendsto p l (𝓝 q))
      (e : unitI * q * unitI = s • q) :
      ‖q‖ = 1 ∧ Tendsto (fun t => -⟪p t, unitI * p t * unitI⟫) l (𝓝 (-s)) := by
    have h2 : ‖q‖ = 1 := tendsto_nhds_unique (h.norm.congr hp1) tendsto_const_nhds
    have h3 : Tendsto (fun t => -⟪p t, unitI * p t * unitI⟫) l (𝓝 (-⟪q, unitI * q * unitI⟫)) :=
      (h.inner ((h.const_mul unitI).mul_const unitI)).neg
    rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, h2, one_pow, mul_one] at h3
    exact ⟨h2, h3⟩
  obtain ⟨n0, l0⟩ := hl h0 e0
  obtain ⟨n1, l1⟩ := hl h1 e1
  rcases eq_const_or_eq_crossForm (hasDerivAt_rate hp1 hp) l0 l1 with ⟨hs, hc⟩ | ⟨hs0, hs1, τ, hc⟩
  · have h2 : s₀ ^ 2 = 1 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (n0 ▸ one_ne_zero)) e0
    have h3 (t : ℝ) : unitI * p t * unitI = s₀ • p t := by
      have h4 : ⟪p t, unitI * p t * unitI⟫ = s₀ := neg_injective (hc t)
      have h5 : ‖unitI * p t * unitI - s₀ • p t‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_unitI_mul_mul, unitI_unitI_mul_mul]
        simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hp1, h4,
          real_inner_comm (p t) (unitI * p t * unitI), norm_smul, Real.norm_eq_abs, mul_one, sq_abs]
        linear_combination -h2
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
    have h4 (t : ℝ) : p t = p 0 := is_const_of_deriv_eq_zero (fun t => (hp t).differentiableAt)
      (fun t => by
        rw [(hp t).deriv, h3, real_inner_smul_right, real_inner_self_eq_norm_sq, hp1]
        simp) t 0
    exact .inl ⟨neg_injective hs, fun t => (h4 t).trans
      (tendsto_nhds_unique h0 (tendsto_const_nhds.congr fun t => (h4 t).symm)).symm⟩
  · obtain rfl : s₀ = 1 := neg_injective hs0
    obtain rfl : s₁ = -1 := by linarith
    have hL (t : ℝ) : ⟪p t, unitI * p t * unitI⟫ =
        flowStable (t + τ) ^ 2 - flowUnstable (t + τ) ^ 2 := by
      have h2 := hc t
      rw [crossForm] at h2
      linarith
    have hu (s : ℝ) (k : ℝ → ℝ) (l : Filter ℝ) [l.NeBot] (q : ℍ[ℝ]) (hs : s * s = 1)
        (hk0 : ∀ t, k t ≠ 0)
        (hk : ∀ t, HasDerivAt k ((flowStable t ^ 2 - flowUnstable t ^ 2 - s) * k t) t)
        (hq : unitI * q * unitI = s • q) (hpq : Tendsto p l (𝓝 q))
        (hkl : Tendsto (fun t => k (t + τ)) l (𝓝 1)) (t : ℝ) :
        p t + s • (unitI * p t * unitI) = (2 * k (t + τ)) • q := by
      have h2 := exists_eq_smul_of_hasDerivAt (h := fun t => k (t + τ))
        (f' := fun t => ⟪p t, unitI * p t * unitI⟫ - s) (fun t => hk0 _)
        (fun t => ((hk (t + τ)).comp_add_const t τ).congr_deriv (by rw [hL]))
        (hasDerivAt_add_smul_unitI hp hs)
      have h3 := hkl.smul_const ((k (0 + τ))⁻¹ • (p 0 + s • (unitI * p 0 * unitI)))
      have h4 := hpq.add ((((hpq.const_mul unitI).mul_const unitI)).const_smul s)
      rw [hq, smul_smul, hs, one_smul] at h4
      have h5 := tendsto_nhds_unique (h3.congr fun t => (h2 t).symm) h4
      rw [h2 t, ← one_smul ℝ ((k (0 + τ))⁻¹ • _), h5]
      module
    have h2 := hu 1 flowStable atBot p₀ (by norm_num) (fun t => (flowStable_pos t).ne') (fun t => by
      refine (hasDerivAt_flowStable t).congr_deriv ?_
      linear_combination -(flowStable t) * flowUnstable_sq_add t) e0 h0
        (tendsto_flow_atBot.2.comp (tendsto_atBot_add_const_right _ τ tendsto_id))
    have h3 := hu (-1) flowUnstable atTop p₁ (by norm_num) (fun t => (flowUnstable_pos t).ne')
      (fun t => by
        refine (hasDerivAt_flowUnstable t).congr_deriv ?_
        linear_combination (flowUnstable t) * flowUnstable_sq_add t) e1 h1
        (tendsto_flow_atTop.1.comp (tendsto_atTop_add_const_right _ τ tendsto_id))
    refine .inr ⟨rfl, rfl, τ, fun t => ?_⟩
    have h4 := congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) (h2 t) (h3 t))
    rw [show flowStable (t + τ) • p₀ + flowUnstable (t + τ) • p₁ = (1 / 2 : ℝ) •
      ((2 * flowStable (t + τ)) • p₀ + (2 * flowUnstable (t + τ)) • p₁) by module, ← h4]
    module

end Spinor

end FurtherTheory.TorusCube
