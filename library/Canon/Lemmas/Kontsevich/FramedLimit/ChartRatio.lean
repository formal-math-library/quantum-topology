/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.Invariance.FormBound
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Lower bounds from an injective derivative

A function of the plane with a strict derivative at a point that does not vanish in some directions
is bounded below near the point in these directions.  For a smooth curve that moves with the time,
with the time and the parameter of the curve as coordinates of the plane, this bounds the difference
of the velocities of two points of the curve, one at the time `0` and one at the time `u`, by the
distance of the two points.

## Main results

* `Kontsevich.FramedLimit.exists_le_norm_sub_of_injective`,
  `Kontsevich.FramedLimit.exists_le_norm_sub_time`: the lower bounds.
* `Kontsevich.FramedLimit.exists_chart_ratio_bound`: the bound of the velocities.
-/

open Set Filter Asymptotics
open scoped ContDiff Topology NNReal

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

/-- Near a point at which the derivative is injective the values of a function are apart by at
least a constant times the distance of the points. -/
theorem exists_le_norm_sub_of_injective {g : ℝ × ℝ → ℂ} {L : ℝ × ℝ →L[ℝ] ℂ} {p : ℝ × ℝ}
    (hg : HasStrictFDerivAt g L p) (hL : Function.Injective L) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ q : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (p, p),
      k * ‖q.1 - q.2‖ ≤ ‖g q.1 - g q.2‖ := by
  obtain ⟨M, hM, hLM⟩ := (L : ℝ × ℝ →ₗ[ℝ] ℂ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hL)
  have hM' : (0 : ℝ) < M := hM
  refine ⟨(M : ℝ)⁻¹ / 2, by positivity, ?_⟩
  have hlo := hg.isLittleO.def (c := (M : ℝ)⁻¹ / 2) (by positivity)
  filter_upwards [hlo] with q hq
  have h1 : ‖q.1 - q.2‖ ≤ M * ‖L (q.1 - q.2)‖ := by
    have := hLM.le_mul_dist q.1 q.2
    rw [dist_eq_norm, dist_eq_norm] at this
    simpa [map_sub] using this
  have h2 : (M : ℝ)⁻¹ * ‖q.1 - q.2‖ ≤ ‖L (q.1 - q.2)‖ := by
    rw [inv_mul_le_iff₀ hM']
    exact h1
  have h3 := norm_sub_norm_le (L (q.1 - q.2)) (g q.1 - g q.2)
  rw [norm_sub_rev (L _)] at h3
  linarith

/-- Near a point at which the derivative in the first variable does not vanish the values of a
function at two points with the same second variable are apart by at least a constant times the
distance of the first variables. -/
theorem exists_le_norm_sub_time {g : ℝ × ℝ → ℂ} {L : ℝ × ℝ →L[ℝ] ℂ} {p : ℝ × ℝ}
    (hg : HasStrictFDerivAt g L p) (hL : L (1, 0) ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 p, k * |p.1 - y.1| ≤ ‖g (p.1, y.2) - g y‖ := by
  have hL' : 0 < ‖L (1, 0)‖ := norm_pos_iff.2 hL
  refine ⟨‖L (1, 0)‖ / 2, by positivity, ?_⟩
  have hlo := hg.isLittleO.def (c := ‖L (1, 0)‖ / 2) (by positivity)
  have ht : Tendsto (fun y : ℝ × ℝ => ((p.1, y.2), y)) (𝓝 p) (𝓝 (p, p)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [ht.eventually hlo] with y hy
  have h1 : ((p.1, y.2) : ℝ × ℝ) - y = (p.1 - y.1) • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  have h2 : ‖((p.1 - y.1) • ((1 : ℝ), (0 : ℝ)) : ℝ × ℝ)‖ = |p.1 - y.1| := by
    rw [norm_smul, Real.norm_eq_abs]
    simp
  simp only [h1, map_smul, h2] at hy
  have h3 := norm_sub_norm_le ((p.1 - y.1) • L (1, 0)) (g (p.1, y.2) - g y)
  rw [norm_sub_rev (_ • L _), norm_smul, Real.norm_eq_abs] at h3
  linarith

/-- The velocity of a curve that moves smoothly with the time is jointly smooth. -/
theorem contDiff_deriv_snd {g : ℝ → ℝ → ℂ} (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (g p.1) p.2 := by
  have h1 : (fun p : ℝ × ℝ => deriv (g p.1) p.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p (0, 1) := funext fun p =>
    (hasDerivAt_snd_of_contDiffOn isOpen_univ hg.contDiffOn (mem_univ p)).deriv
  rw [h1]
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

/-- **Velocities of a moving curve.**  Let the time `u` and the parameter `v` be coordinates of the
plane near the point `g 0 0` of a smooth moving curve.  Then at small times and parameters the
difference of the velocities, for the parameter `r`, of the points `g 0 (σ r)` and `g u (σ' r)`,
with signs `σ` and `σ'`, is at most a constant times their distance if the signs are equal, and
this over `u + r` if they are different. -/
theorem exists_chart_ratio_bound {g : ℝ → ℝ → ℂ} (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2)
    {L : ℝ × ℝ →L[ℝ] ℂ} (hL : HasStrictFDerivAt (fun p : ℝ × ℝ => g p.1 p.2) L (0, 0))
    (hinj : Function.Injective L) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ u ∈ Ioo 0 r₀, ∀ r ∈ Ioo 0 r₀, ∀ σ σ' : ℝ,
      (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) →
        ‖σ • deriv (g 0) (σ * r) - σ' • deriv (g u) (σ' * r)‖ ≤
          C * (if σ = σ' then 1 else (u + r)⁻¹) * ‖g 0 (σ * r) - g u (σ' * r)‖ := by
  obtain ⟨k, hk, hkev⟩ := exists_le_norm_sub_of_injective hL hinj
  have hD := contDiff_deriv_snd hg
  obtain ⟨M, S, hS, hM⟩ := (hD.contDiffAt (x := ((0 : ℝ), (0 : ℝ)))).of_le
    (m := 1) (by norm_cast) |>.exists_lipschitzOnWith
  have hB := (hD.continuous.norm.tendsto ((0 : ℝ), (0 : ℝ))).eventually_lt_const (lt_add_one _)
  obtain ⟨r₁, hr₁, hk'⟩ := Metric.eventually_nhds_iff.1 hkev
  obtain ⟨r₂, hr₂, hMB⟩ := Metric.eventually_nhds_iff.1 (hB.and hS)
  set B : ℝ := ‖deriv (g 0) 0‖ + 1 with hBdef
  have hB0 : 0 < B := by positivity
  refine ⟨M / k + 4 * B / k, min r₁ r₂, by positivity, lt_min hr₁ hr₂,
    fun u hu r hr σ σ' hσ hσ' => ?_⟩
  have hu1 : u < r₁ := hu.2.trans_le (min_le_left _ _)
  have hu2 : u < r₂ := hu.2.trans_le (min_le_right _ _)
  have hr1 : r < r₁ := hr.2.trans_le (min_le_left _ _)
  have hr2 : r < r₂ := hr.2.trans_le (min_le_right _ _)
  have habs : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → |τ * r| = r := by
    rintro τ (rfl | rfl)
    · rw [one_mul, abs_of_pos hr.1]
    · rw [neg_one_mul, abs_neg, abs_of_pos hr.1]
  have hdist : ∀ τ a : ℝ, (τ = 1 ∨ τ = -1) → ∀ ρ : ℝ, |a| < ρ → r < ρ →
      dist ((a, τ * r) : ℝ × ℝ) (0, 0) < ρ := by
    intro τ a hτ ρ ha hrρ
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, habs τ hτ]
    exact max_lt ha hrρ
  have hu0 : |u| = u := abs_of_pos hu.1
  have hlow := hk' (y := (((0 : ℝ), σ * r), (u, σ' * r))) (by
    rw [Prod.dist_eq]
    exact max_lt (hdist σ 0 hσ r₁ (by simpa using hr₁) hr1) (hdist σ' u hσ' r₁ (by rwa [hu0]) hr1))
  have hb0 := hMB (hdist σ 0 hσ r₂ (by simpa using hr₂) hr2)
  have hb1 := hMB (hdist σ' u hσ' r₂ (by rwa [hu0]) hr2)
  simp only at hlow hb0 hb1
  have hone : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ‖τ‖ = 1 := by
    rintro τ (rfl | rfl) <;> simp
  have hC0 : 0 ≤ ‖g 0 (σ * r) - g u (σ' * r)‖ := norm_nonneg _
  by_cases hσσ : σ = σ'
  · subst hσσ
    rw [if_pos rfl, mul_one, ← smul_sub, norm_smul, hone σ hσ, one_mul]
    have h1 := hM.dist_le_mul _ hb0.2 _ hb1.2
    have h2 : dist ((0 : ℝ), σ * r) (u, σ * r) = u := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, hu0, max_eq_left hu.1.le]
    have h3 : ‖((0 : ℝ), σ * r) - (u, σ * r)‖ = u := by rw [← dist_eq_norm, h2]
    rw [h2, dist_eq_norm] at h1
    rw [h3] at hlow
    calc _ ≤ M * u := h1
      _ = M / k * (k * u) := by field_simp
      _ ≤ M / k * ‖g 0 (σ * r) - g u (σ * r)‖ := by gcongr
      _ ≤ _ := by
        have : 0 ≤ 4 * B / k := by positivity
        gcongr
        linarith
  · rw [if_neg hσσ]
    have h2 : |σ * r - σ' * r| = 2 * r := by
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
      · exact absurd rfl hσσ
      · rw [show (1 : ℝ) * r - -1 * r = 2 * r by ring, abs_of_pos (by linarith [hr.1])]
      · rw [show (-1 : ℝ) * r - 1 * r = -(2 * r) by ring, abs_neg, abs_of_pos (by linarith [hr.1])]
      · exact absurd rfl hσσ
    have h3 : (u + r) / 2 ≤ ‖((0 : ℝ), σ * r) - (u, σ' * r)‖ := by
      rw [← dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, hu0, h2]
      have := le_max_left u (2 * r)
      have := le_max_right u (2 * r)
      linarith [hr.1]
    have h4 : k * ((u + r) / 2) ≤ ‖g 0 (σ * r) - g u (σ' * r)‖ :=
      (mul_le_mul_of_nonneg_left h3 hk.le).trans hlow
    have hur : 0 < u + r := by linarith [hu.1, hr.1]
    calc _ ≤ ‖σ • deriv (g 0) (σ * r)‖ + ‖σ' • deriv (g u) (σ' * r)‖ := norm_sub_le _ _
      _ ≤ B + B := by
        rw [norm_smul, norm_smul, hone σ hσ, hone σ' hσ', one_mul, one_mul]
        exact add_le_add hb0.1.le hb1.1.le
      _ = 4 * B / k * (u + r)⁻¹ * (k * ((u + r) / 2)) := by field_simp; ring
      _ ≤ 4 * B / k * (u + r)⁻¹ * ‖g 0 (σ * r) - g u (σ' * r)‖ := by gcongr
      _ ≤ _ := by
        have : 0 ≤ M / k := by positivity
        gcongr
        linarith

end Kontsevich.FramedLimit

end
