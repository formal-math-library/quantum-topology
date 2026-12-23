/-
The trace of the holonomy of a flat connection along a family of loops.
-/
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The holonomy of a flat family is constant up to conjugation

Let `α θ τ` and `β θ τ` be the values of a flat connection on the two velocities of a family of
loops, so `∂α/∂θ - ∂β/∂τ = [α, β]`, and let `u θ` solve `u' = -α u`, `u 0 = 1`.  Then
`SingularInstanton.hasDerivAt_re_transport` says that the real part of `u θ (2π)` is stationary in
`θ`: the curve `(1 - h β) u (1 + h β 0)` is a transport of `α (θ + h)` up to an error `o(h)`.
-/

open scoped Quaternion Topology Real
open Metric Filter

noncomputable section

namespace SingularInstanton

variable {α β α' β' u : ℝ → ℝ → ℍ[ℝ]}

/-- A solution of the transport equation of an imaginary form has norm one. -/
theorem norm_eq_one_of_transport {γ w : ℝ → ℍ[ℝ]} (hγ : ∀ t, (γ t).re = 0) (hw0 : w 0 = 1)
    (hw : ∀ t, HasDerivAt w (-(γ t) * w t) t) (t : ℝ) : ‖w t‖ = 1 := by
  have hd : ∀ t, HasDerivAt (fun t => star (w t) * w t) 0 t := fun t => by
    refine ((hasDerivAt_star (hw t)).mul (hw t)).congr_deriv ?_
    rw [star_mul, star_neg, Quaternion.star_eq_neg.2 (hγ t), neg_neg, mul_assoc, neg_mul,
      mul_neg, add_neg_cancel]
  have h1 : star (w t) * w t = 1 := by
    rw [is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0,
      hw0, star_one, one_mul]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_star, norm_one] at h2
  exact (mul_self_eq_one_iff.1 h2).resolve_right fun h => by linarith [norm_nonneg (w t)]

/-- Along a flat family of loops the real part of the holonomy is stationary. -/
theorem hasDerivAt_re_transport {I : Set ℝ} (hI : IsOpen I) {θ : ℝ} (hθ : θ ∈ I)
    (hα : ∀ t ∈ I, ∀ τ, HasDerivAt (fun r => α r τ) (α' t τ) t)
    (hα' : ∀ τ, ContinuousAt (fun p : ℝ × ℝ => α' p.1 p.2) (θ, τ))
    (hβ : ∀ τ, HasDerivAt (β θ) (β' θ τ) τ) (hper : β θ (2 * π) = β θ 0)
    (hflat : ∀ τ, α' θ τ - β' θ τ = α θ τ * β θ τ - β θ τ * α θ τ)
    (hre : ∀ t ∈ I, ∀ τ, (α t τ).re = 0) (hu0 : ∀ t ∈ I, u t 0 = 1)
    (hu : ∀ t ∈ I, ∀ τ, HasDerivAt (u t) (-(α t τ) * u t τ) τ) :
    HasDerivAt (fun t => (u t (2 * π)).re) 0 θ := by
  have hc : IsCompact (Set.Icc (0 : ℝ) (2 * π)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn
    (f := α' θ) fun τ _ => ((hα' τ).comp (f := fun τ : ℝ => (θ, τ))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn
    (f := β θ) fun τ _ => (hβ τ).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h0)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc0
  set ε := c / (4 * π)
  have hε : 0 < ε := by positivity
  have hunif : ∀ᶠ t in 𝓝 θ, ∀ τ ∈ Set.Icc (0 : ℝ) (2 * π), ‖α' t τ - α' θ τ‖ ≤ ε := by
    refine hc.eventually_forall_of_forall_eventually fun τ _ => ?_
    have h : Tendsto (fun p : ℝ × ℝ => ‖α' p.1 p.2 - α' θ p.2‖) (𝓝 (θ, τ)) (𝓝 0) := by
      have := ((hα' τ).sub ((hα' τ).comp_of_eq (f := fun p : ℝ × ℝ => (θ, p.2))
        (continuousAt_const.prodMk continuousAt_snd) rfl)).norm
      simpa [ContinuousAt] using this
    exact h.eventually (eventually_le_nhds hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hunif.and (hI.mem_nhds hθ))
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0,
      2 * π * ((ε + |h| * (M + ε) * K) * (1 + |h| * K)) + 2 * |h| * K ^ 2 < c := by
    have hcont : Continuous fun h : ℝ =>
        2 * π * ((ε + |h| * (M + ε) * K) * (1 + |h| * K)) + 2 * |h| * K ^ 2 := by fun_prop
    refine (hcont.tendsto 0).eventually (gt_mem_nhds ?_)
    have e : 2 * π * ε = c / 2 := by simp only [ε]; field_simp; ring
    simp only [abs_zero, zero_mul, add_zero, mul_one, mul_zero, e]
    linarith
  filter_upwards [hsmall, ball_mem_nhds (0 : ℝ) hδ] with h hh hhδ
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hhδ
  have hin : ∀ t ∈ ball θ δ, t ∈ I := fun t ht => (hball t ht).2
  have hhI : θ + h ∈ I := hin _ (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hhδ)
  -- first order expansion of `α`
  have hexp : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * π),
      ‖α (θ + h) τ - α θ τ - h • α' θ τ‖ ≤ ε * |h| := fun τ hτ => by
    have hd : ∀ t ∈ ball θ δ, HasDerivWithinAt (fun r => α r τ - r • α' θ τ)
        (α' t τ - α' θ τ) (ball θ δ) t := fun t ht =>
      (((hα t (hin t ht) τ).sub ((hasDerivAt_id t).smul_const (α' θ τ))).congr_deriv
        (by simp)).hasDerivWithinAt
    have := (convex_ball θ δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun t ht => (hball t ht).1 τ hτ) (mem_ball_self hδ)
      (show θ + h ∈ ball θ δ by rw [mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hhδ)
    rw [add_sub_cancel_left, Real.norm_eq_abs, add_smul,
      show α (θ + h) τ - (θ • α' θ τ + h • α' θ τ) - (α θ τ - θ • α' θ τ) =
        α (θ + h) τ - α θ τ - h • α' θ τ by abel] at this
    exact this
  have hu1 : ∀ τ, ‖u θ τ‖ = 1 := norm_eq_one_of_transport (hre θ hθ) (hu0 θ hθ) (hu θ hθ)
  have hw1 : ∀ τ, ‖u (θ + h) τ‖ = 1 :=
    norm_eq_one_of_transport (hre _ hhI) (hu0 _ hhI) (hu _ hhI)
  set w := u (θ + h)
  set q := 1 + h • β θ 0 with hq
  set z := fun τ => (1 - h • β θ τ) * u θ τ * q with hz
  set D := fun τ => ((α (θ + h) τ - α θ τ - h • α' θ τ) -
    h • ((α (θ + h) τ - α θ τ) * β θ τ)) * u θ τ * q with hD
  have hzd : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * π),
      HasDerivWithinAt (fun τ => star (w τ) * z τ) (star (w τ) * D τ) (Set.Icc 0 (2 * π)) τ := by
    intro τ _
    have h1 : HasDerivAt z
        ((-(h • β' θ τ)) * u θ τ * q + (1 - h • β θ τ) * (-(α θ τ) * u θ τ) * q) τ :=
      (((((hβ τ).const_smul h).const_sub 1).mul (hu θ hθ τ)).mul_const q).congr_deriv (by
        simp [add_mul])
    refine (((hasDerivAt_star (hu _ hhI τ)).mul h1).congr_deriv ?_).hasDerivWithinAt
    have e : β' θ τ = α' θ τ - (α θ τ * β θ τ - β θ τ * α θ τ) := by
      rw [← hflat τ]
      abel
    rw [star_mul, star_neg, Quaternion.star_eq_neg.2 (hre _ hhI τ), neg_neg, e]
    simp only [hz, hD, mul_add, mul_sub, sub_mul, smul_sub, smul_mul_assoc,
      mul_smul_comm, neg_mul, mul_neg, neg_sub, one_mul, mul_assoc]
    module
  have hqn : ‖q‖ ≤ 1 + |h| * K := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_smul, Real.norm_eq_abs]
    gcongr
    exact hK 0 h0
  have hDn : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * π),
      ‖star (w τ) * D τ‖ ≤ (ε + |h| * (M + ε) * K) * (1 + |h| * K) * |h| := fun τ hτ => by
    have hdiff : ‖α (θ + h) τ - α θ τ‖ ≤ |h| * (M + ε) := by
      rw [show α (θ + h) τ - α θ τ =
        (α (θ + h) τ - α θ τ - h • α' θ τ) + h • α' θ τ by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [hexp τ hτ, hM τ hτ, abs_nonneg h]
    have hM0 : 0 ≤ M + ε := by linarith [(norm_nonneg _).trans (hM τ hτ)]
    rw [norm_mul, norm_star, hw1, one_mul, hD, norm_mul, norm_mul, hu1, mul_one]
    calc ‖α (θ + h) τ - α θ τ - h • α' θ τ - h • ((α (θ + h) τ - α θ τ) * β θ τ)‖ * ‖q‖
        ≤ (ε * |h| + |h| * (|h| * (M + ε) * K)) * (1 + |h| * K) := by
          refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hexp τ hτ) ?_)) hqn
            (norm_nonneg _) (by positivity)
          rw [norm_smul, norm_mul, Real.norm_eq_abs]
          gcongr
          exact hK τ hτ
      _ = (ε + |h| * (M + ε) * K) * (1 + |h| * K) * |h| := by ring
  have hend := norm_image_sub_le_of_norm_deriv_le_segment' hzd
    (fun τ hτ => hDn τ (Set.Ico_subset_Icc_self hτ)) (2 * π) (Set.right_mem_Icc.2 (by positivity))
  set b := β θ 0 with hb
  set T := u θ (2 * π) with hT
  set W := w (2 * π) with hW
  have hz0 : star (w 0) * z 0 = 1 - (h ^ 2) • (b * b) := by
    simp only [hz, hq, w, hu0 _ hhI, hu0 _ hθ, star_one, one_mul, mul_one, ← hb, mul_add,
      sub_mul, smul_mul_assoc, mul_smul_comm]
    module
  have hWW : W * star W = 1 := mul_star_of_norm_eq_one (hw1 _)
  have hz2 : ‖z (2 * π) - (W - (h ^ 2) • (W * (b * b)))‖ ≤
      (ε + |h| * (M + ε) * K) * (1 + |h| * K) * |h| * (2 * π) := by
    have e : z (2 * π) - (W - (h ^ 2) • (W * (b * b))) =
        W * (star W * z (2 * π) - star (w 0) * z 0) := by
      rw [hz0, mul_sub, ← mul_assoc W (star W), hWW, one_mul, mul_sub, mul_one, mul_smul_comm]
    rw [e, norm_mul, hw1, one_mul]
    simpa using hend
  have hzre : (z (2 * π)).re = T.re - h ^ 2 * (T * (b * b)).re := by
    have hcomm : ∀ p r : ℍ[ℝ], (p * r).re = (r * p).re := fun p r => by
      simp [Quaternion.re_mul]; ring
    have e : T * (q * (1 - h • b)) = T - (h ^ 2) • (T * (b * b)) := by
      simp only [hq, mul_sub, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
      module
    show ((1 - h • β θ (2 * π)) * T * q).re = _
    rw [hper, mul_assoc, hcomm, mul_assoc, e]
    simp
  have hre_le : ∀ p : ℍ[ℝ], |p.re| ≤ ‖p‖ := fun p => by
    have h2 : ‖p‖ ^ 2 = p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK])
      (norm_nonneg p) |> abs_le.2
  have hb2 : ∀ p : ℍ[ℝ], ‖p‖ = 1 → |(p * (b * b)).re| ≤ K ^ 2 := fun p hp => by
    refine (hre_le _).trans ?_
    rw [norm_mul, norm_mul, hp, one_mul, sq]
    exact mul_le_mul (hK 0 h0) (hK 0 h0) (norm_nonneg _) hK0
  have hfin := (hre_le (z (2 * π) - (W - (h ^ 2) • (W * (b * b))))).trans hz2
  simp only [Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul, hzre] at hfin
  show ‖W.re - T.re - h • (0 : ℝ)‖ ≤ c * ‖h‖
  rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
  obtain ⟨f1, f2⟩ := abs_le.1 hfin
  obtain ⟨g1, g2⟩ := abs_le.1 (hb2 T (hu1 _))
  obtain ⟨g3, g4⟩ := abs_le.1 (hb2 W (hw1 _))
  have hbound := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  have hsq : h ^ 2 = |h| * |h| := by rw [← sq, sq_abs]
  have hh2 := sq_nonneg h
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left g1 hh2, mul_le_mul_of_nonneg_left g2 hh2,
      mul_le_mul_of_nonneg_left g3 hh2, mul_le_mul_of_nonneg_left g4 hh2]

end SingularInstanton
