/-
Second derivatives of the time on a surface through every point of which a curve rises.
-/
import Canon.Lemmas.Knot.Cobordism.TimeCritical
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rising curves and the second derivative of the time

If from every point of a link cobordism one can reach, at a distance of order `τ`, points that are
later by `τ²`, then at every critical point of the time the second derivative is positive on some
vector.

## Main results

* `FurtherProofs.HaydenSundberg.hasPosHessian_of_forall_rising`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Asymptotics Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {q : E}

/-- The expansion to second order at a critical point. -/
theorem isLittleO_sub_half_hessian (hf : ContDiffAt ℝ 2 f q) (h₁ : fderiv ℝ f q = 0) :
    (fun r => f r - f q - 1 / 2 * fderiv ℝ (fderiv ℝ f) q (r - q) (r - q)) =o[𝓝 q]
      fun r => ‖r - q‖ ^ 2 := by
  set Q := fderiv ℝ (fderiv ℝ f) q
  have hQ : ∀ a b, Q a b = Q b a := hf.isSymmSndFDerivAt (by simp)
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  refine isLittleO_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1
    (((hf.eventually (by simp)).mono fun r hr => hr.differentiableAt (by simp)).and
      (hd.isLittleO.def hε))
  filter_upwards [Metric.ball_mem_nhds q hδ] with r hr
  have hin : ∀ {s}, s ∈ Metric.closedBall q (dist r q) → s ∈ Metric.ball q δ := fun hs =>
    Metric.mem_ball.2 ((Metric.mem_closedBall.1 hs).trans_lt (Metric.mem_ball.1 hr))
  have hder : ∀ s ∈ Metric.closedBall q (dist r q), HasFDerivWithinAt
      (fun s => f s - 1 / 2 * Q (s - q) (s - q)) (fderiv ℝ f s - Q (s - q))
        (Metric.closedBall q (dist r q)) s := fun s hs => by
    have hq : HasFDerivAt (fun s => 1 / 2 * Q (s - q) (s - q)) (Q (s - q)) s := by
      refine ((Q.hasFDerivAt_of_bilinear ((hasFDerivAt_id s).sub_const q)
        ((hasFDerivAt_id s).sub_const q)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext w
      simp [hQ w]
      ring
    exact ((h s (hin hs)).1.hasFDerivAt.sub hq).hasFDerivWithinAt
  have hmv := (convex_closedBall q (dist r q)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := ε * dist r q) hder (fun s hs => ?_) (Metric.mem_closedBall_self dist_nonneg)
      (Metric.mem_closedBall.2 le_rfl)
  · have e : f r - 1 / 2 * Q (r - q) (r - q) - (f q - 1 / 2 * Q (q - q) (q - q)) =
        f r - f q - 1 / 2 * Q (r - q) (r - q) := by
      rw [sub_self, map_zero]
      simp
      ring
    rwa [e, ← dist_eq_norm r q, mul_assoc, ← pow_two, dist_eq_norm, ← norm_norm (r - q),
      ← norm_pow] at hmv
  · have := (h s (hin hs)).2
    rw [h₁, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hs) hε.le)

/-- At a critical point from which a function grows by `τ²` within a distance of order `τ` its
second derivative is positive on some vector. -/
theorem exists_hessian_pos_of_growth (hf : ContDiffAt ℝ 2 f q) (h₁ : fderiv ℝ f q = 0) {r : ℝ → E}
    (hr : (fun τ => r τ - q) =O[𝓝[>] 0] fun τ => τ)
    (hinc : ∀ᶠ τ in 𝓝[>] 0, f q + τ ^ 2 ≤ f (r τ)) :
    ∃ v, 0 < fderiv ℝ (fderiv ℝ f) q v v := by
  by_contra! hneg
  have ht : Tendsto r (𝓝[>] 0) (𝓝 q) := by
    have := hr.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa using this.add_const q
  have ho : (fun τ => f (r τ) - f q - 1 / 2 * fderiv ℝ (fderiv ℝ f) q (r τ - q) (r τ - q))
      =o[𝓝[>] 0] fun τ : ℝ => τ ^ 2 :=
    ((isLittleO_sub_half_hessian hf h₁).comp_tendsto ht).trans_isBigO (hr.norm_left.pow 2)
  obtain ⟨τ, h1, h2, h3⟩ := ((ho.def (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (hinc.and self_mem_nhdsWithin)).exists
  have h3 : 0 < τ := h3
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg τ)] at h1
  linarith [(abs_le.1 h1).2, hneg (r τ - q), pow_pos h3 2]

end Calculus

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- If from every point of the surface one reaches, within a distance of order `τ`, points of it
that are later by `τ²`, then at the critical points of the time the second derivative is positive
on some vector. -/
theorem hasPosHessian_of_forall_rising {S : LinkCobordism L₀ L₁}
    (h : ∀ p ∈ S.carrier, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      ((fun τ => γ τ - p) =O[𝓝[>] 0] fun τ => τ) ∧
        ∀ᶠ τ in 𝓝[>] 0, γ τ ∈ S.carrier ∧ p.2 + τ ^ 2 ≤ (γ τ).2) :
    S.HasPosHessian := by
  intro V φ hφ q hq hd
  obtain ⟨γ, hγ, hγS⟩ := h _ (hφ.mapsTo hq)
  have hγt : Tendsto γ (𝓝[>] 0) (𝓝 (φ q)) := by
    simpa using (hγ.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const (φ q)
  have hne : ∀ W : Set (ℝ × ℝ), W ⊆ V → IsOpen W → q ∈ W → ∀ᶠ s in 𝓝[>] 0, γ s ∈ φ '' W := by
    intro W hW hWo hqW
    obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image hW hWo
    filter_upwards [hγt (hU.mem_nhds (hUeq.subset (mem_image_of_mem φ hqW)).2), hγS] with s hs hs'
    exact hUeq.symm.subset ⟨hs'.1, hs⟩
  have hsel : ∀ s, ∃ r, γ s ∈ φ '' V → r ∈ V ∧ φ r = γ s := fun s => by
    by_cases hs : γ s ∈ φ '' V
    · exact hs.imp fun r hr _ => hr
    · exact ⟨q, fun h => absurd h hs⟩
  choose c hc using hsel
  have hcV : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (c s) = γ s :=
    (hne V subset_rfl hφ.isOpen hq).mono fun s hs => (hc s hs).2
  have hct : Tendsto c (𝓝[>] 0) (𝓝 q) := by
    intro W hW
    obtain ⟨W', hW', hW'o, hqW'⟩ := mem_nhds_iff.1 (inter_mem hW (hφ.isOpen.mem_nhds hq))
    show ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ W
    filter_upwards [hne W' (hW'.trans inter_subset_right) hW'o hqW',
      hne V subset_rfl hφ.isOpen hq] with s ⟨r, hr, hrs⟩ hsV
    have e : r = c s := hφ.injOn (hW' hr).2 (hc s hsV).1 (hrs.trans (hc s hsV).2.symm)
    exact e ▸ (hW' hr).1
  obtain ⟨K, -, hK⟩ := (fderiv ℝ φ q).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (hφ.injective_fderiv hq))
  have hrev : (fun r => r - q) =O[𝓝 q] fun r => fderiv ℝ φ q (r - q) :=
    IsBigO.of_bound K <| .of_forall fun r => by simpa using hK.le_mul_dist (r - q) 0
  have hsub : (fun r => r - q) =O[𝓝 q] fun r => φ r - φ q :=
    hrev.trans (((hφ.differentiableAt hq).hasFDerivAt.isLittleO.trans_isBigO
      hrev).right_isBigO_add.congr_right fun r => sub_add_cancel _ _)
  refine exists_hessian_pos_of_growth (r := c) (((hφ.contDiffOn.contDiffAt
    (hφ.isOpen.mem_nhds hq)).snd).of_le (by norm_cast)) hd ((hsub.comp_tendsto hct).trans
      (hγ.congr' (hcV.mono fun s hs => by simp [hs]) .rfl)) ?_
  filter_upwards [hcV, hγS] with s hs hs'
  rw [hs]
  exact hs'.2

end FurtherProofs.HaydenSundberg

end
