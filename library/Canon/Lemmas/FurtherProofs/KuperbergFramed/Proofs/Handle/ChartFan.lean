/-
Fans which are a surface chart in a half ball.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanNormal
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckAway

/-!
# Fans which are a chart near a point of the plane

Where a fan is a surface chart in a half ball around a point of the boundary plane, its velocity is
continuous up to the surface, for every framing. So the condition on the arrival concerns the frame
at this point only.

## Main results

* `fanVelocity_of_chart`, `tendsto_fanVelocity_of_chart`: the velocity and its limit.
* `arrivesAt_of_chart`: the condition on the arrival.
* `frameColumn_of_isFan`: the condition for the framing of the fan.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (fanVelocity IsFan)
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {Θ e κ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {x v : VecThree} {r : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The velocity of a fan which is a chart in a half ball.** -/
theorem fanVelocity_of_chart (hκ : ContMDiff (𝓡 3) (𝓡 3) ∞ κ) (hr : 0 < r)
    (hΘ : ∀ v, ‖v‖ ≤ 1 → v 2 ≤ 0 → Θ (x + r • v) = κ v) (hv : ‖v‖ < 1) (hv2 : v 2 < 0) :
    fanVelocity F Θ (x + r • v) = r⁻¹ • frameColumn F κ 2 v := by
  have hA : HasFDerivAt (fun w : VecThree => r⁻¹ • (w - x)) (r⁻¹ • .id ℝ VecThree) (x + r • v) :=
    ((hasFDerivAt_id (x + r • v)).sub_const x).const_smul r⁻¹
  have hAv : r⁻¹ • (x + r • v - x) = v := by rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have he : Θ =ᶠ[𝓝 (x + r • v)] fun w => κ (r⁻¹ • (w - x)) := by
    have h1 : ∀ᶠ w in 𝓝 (x + r • v), ‖r⁻¹ • (w - x)‖ < 1 ∧ (r⁻¹ • (w - x)) 2 < 0 := by
      have h2 : Continuous fun u : VecThree => u 2 := by fun_prop
      exact (hA.continuousAt.norm.eventually (gt_mem_nhds
        (show ‖r⁻¹ • (x + r • v - x)‖ < 1 by rwa [hAv]))).and
          ((h2.continuousAt.comp hA.continuousAt).eventually (gt_mem_nhds (by
            rwa [Function.comp_apply, hAv])))
    filter_upwards [h1] with w hw
    have h2 : x + r • (r⁻¹ • (w - x)) = w := by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    exact (congrArg Θ h2.symm).trans (hΘ _ hw.1.le hw.2.le)
  rw [fanVelocity_congr he]
  have hd : ∀ u, u = v → HasMFDerivAt (𝓡 3) (𝓡 3) κ u
      (mfderiv (𝓡 3) (𝓡 3) κ v : VecThree →L[ℝ] VecThree) := by
    rintro _ rfl
    exact (hκ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := ((hd _ hAv).comp (x + r • v) hA.hasMFDerivAt).mfderiv
  have key : ∀ p p' : M, p = p' → ∀ u u' : VecThree, u = r⁻¹ • u' →
      ((F p).symm u : VecThree) = r⁻¹ • ((F p').symm u' : VecThree) := by
    rintro p _ rfl u u' rfl
    exact map_smul (F p).symm _ _
  refine key _ _ (congrArg κ hAv) _ _ ?_
  refine (congrArg (fun L : VecThree →L[ℝ] VecThree => L (EuclideanSpace.single 2 1)) h1).trans ?_
  have h2 : ∀ L : VecThree →L[ℝ] VecThree,
      L.comp (r⁻¹ • .id ℝ VecThree) (EuclideanSpace.single 2 1) =
        r⁻¹ • L (EuclideanSpace.single 2 1) := fun L => by simp
  exact h2 _

/-- **The direction in which it arrives.** -/
theorem tendsto_fanVelocity_of_chart (hF : IsFraming o F) (hκ : ContMDiff (𝓡 3) (𝓡 3) ∞ κ)
    (hx : x 2 = 0) (hr : 0 < r) (hΘ : ∀ v, ‖v‖ ≤ 1 → v 2 ≤ 0 → Θ (x + r • v) = κ v) (hv : ‖v‖ < 1)
    (h0 : frameColumn F κ 2 v ≠ 0) :
    Tendsto (fun w => ‖fanVelocity F Θ w‖⁻¹ • fanVelocity F Θ w) (𝓝[{w | 0 < -1 * w 2}] (x + r • v))
      (𝓝 (‖frameColumn F κ 2 v‖⁻¹ • frameColumn F κ 2 v)) := by
  have hA : Continuous fun w : VecThree => r⁻¹ • (w - x) := by fun_prop
  have hAv : r⁻¹ • (x + r • v - x) = v := by rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have h1 : ContinuousAt (fun w => ‖frameColumn F κ 2 w‖⁻¹ • frameColumn F κ 2 w) v := by
    have h2 := (continuous_frameColumn hF hκ 2).continuousAt (x := v)
    exact (h2.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul h2
  have h2 := (h1.tendsto.comp ((hA.tendsto (x + r • v)).mono_right (congrArg 𝓝 hAv).le)).mono_left
    (nhdsWithin_le_nhds (s := {w : VecThree | 0 < -1 * w 2}))
  refine h2.congr' ?_
  have h3 : ∀ᶠ w in 𝓝 (x + r • v), ‖r⁻¹ • (w - x)‖ < 1 :=
    hA.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖r⁻¹ • (x + r • v - x)‖ < 1 by rwa [hAv]))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3] with w hw hw1
  have h4 : (r⁻¹ • (w - x)) 2 < 0 := by
    have h5 : (r⁻¹ • (w - x)) 2 = r⁻¹ * w 2 := by simp [hx]
    rw [h5]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hr) (by linarith [show 0 < -1 * w 2 from hw])
  have h5 := fanVelocity_of_chart (F := F) hκ hr hΘ hw1 h4
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at h5
  rw [Function.comp_apply, h5, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, mul_inv, inv_inv,
    smul_smul, mul_right_comm, mul_inv_cancel₀ hr.ne', one_mul]

/-- **The condition on the arrival.** -/
theorem arrivesAt_of_chart (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hκ : IsSurfaceChart o h κ) (hx : x 2 = 0) (hr : 0 < r)
    (hΘ : ∀ v, ‖v‖ ≤ 1 → v 2 ≤ 0 → Θ (x + r • v) = κ v) (hv : ‖v‖ < 1) (hv2 : v 2 = 0)
    (hlt : -1 * frameColumn F κ 2 v 0 < ‖frameColumn F κ 2 v‖)
    (hN : ∃ c : ℝ, frameColumn F κ 2 v = c • gradVec F h (κ v)) : ArrivesAt F h Θ (x + r • v) := by
  have h0 : frameColumn F κ 2 v ≠ 0 := fun h => by simp [h] at hlt
  have hΘv := hΘ v hv.le hv2.le
  have hκv : h (κ v) = 0 := apply_eq_zero_of_mem hκ hv2
  refine ⟨_, tendsto_fanVelocity_of_chart hF hκ.1 hx hr hΘ hv h0, ?_, fun c hc hcS hc0 => ?_,
    fun hS => absurd ?_ hS⟩
  · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact (inv_mul_lt_one₀ (norm_pos_iff.2 h0)).2 hlt
  · obtain ⟨c', hc'⟩ := hN
    have h1 : ∀ t, h (c t) = 0 := fun t => by
      have h2 : 0 ≤ -1 * h (c t) := (hcS t).1
      have h3 : -1 * h (c t) ≤ 0 := (hcS t).2
      linarith
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ)) = 0 := by
      have h3 := (hh.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
        (hc.mdifferentiableAt (by simp)).hasMFDerivAt
      have h4 : h ∘ c = fun _ => 0 := funext h1
      rw [h4] at h3
      exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
        (hasMFDerivAt_unique h3 (hasMFDerivAt_const (0 : ℝ) (0 : ℝ)))
    have h3 : ∀ p, p = κ v → ∀ w : VecThree, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p w : ℝ) = 0 →
        inner ℝ (gradVec F h (κ v)) ((F p).symm w) = 0 := by
      rintro _ rfl w hw
      refine Eq.trans ?_ ((mfderiv_eq_sum_frameGradient F h (κ v) w).symm.trans hw)
      simp [PiLp.inner_apply, gradVec_apply]
    have key : ∀ p p', p = p' → ∀ u : VecThree,
        ((F p).symm u : VecThree) = (F p').symm u := by
      rintro p _ rfl u
      rfl
    rw [real_inner_smul_left, hc', real_inner_smul_left]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine Eq.trans ?_ (h3 (c 0) (hc0.trans hΘv) _ h2)
    exact congrArg (inner ℝ _) (key _ _ hc0.symm _)
  · show -1 * h (Θ (x + r • v)) ≤ 0
    rw [hΘv, hκv, mul_zero]

/-- The differential of a surface chart does not vanish. -/
theorem frameColumn_two_ne_zero (hF : IsFraming o F) (hκ : IsSurfaceChart o h κ) (v : VecThree) :
    frameColumn F κ 2 v ≠ 0 := fun h0 => by
  have := det_frameColumn_pos hF hκ v
  simp [h0] at this

/-- **The framing of the fan satisfies the condition.** -/
theorem frameColumn_of_isFan (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hκ : IsSurfaceChart o h κ)
    (hfan : IsFan F {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} γ (-1) e Θ) (hx : x 2 = 0) (hr : 0 < r)
    (hΘ : ∀ v, ‖v‖ ≤ 1 → v 2 ≤ 0 → Θ (x + r • v) = κ v) (hv : ‖v‖ < 1) (hv2 : v 2 = 0)
    (hγ : ∀ j, κ v ≠ γ j 1) (hN : gradVec F h (κ v) ≠ 0) :
    -1 * frameColumn F κ 2 v 0 < ‖frameColumn F κ 2 v‖ ∧
      ∃ c : ℝ, frameColumn F κ 2 v = c • gradVec F h (κ v) := by
  have h0 := frameColumn_two_ne_zero hF hκ v
  have hn := norm_pos_iff.2 h0
  have hΘv := hΘ v hv.le hv2.le
  have hx2 : (x + r • v) 2 = 0 := by simp [hx, hv2]
  have := neBot_nhdsWithin_half (ε := -1) (by norm_num) (x := x + r • v) (by rw [hx2, mul_zero])
  have h1 := tendsto_fanVelocity_of_chart hF hκ.1 hx hr hΘ hv h0
  obtain ⟨ν, h2, h3, -⟩ := hfan.2.2.2.2.2.2.2.1 (x + r • v) hx2 fun j => hΘv ▸ hγ j
  have h4 := tendsto_nhds_unique h1 (tendsto_fanVelocity hF hh (.inr rfl) hκ hfan hv2 hγ hN hx2 hΘv)
  rw [← tendsto_nhds_unique h1 h2, PiLp.smul_apply, smul_eq_mul, mul_left_comm] at h3
  refine ⟨(inv_mul_lt_one₀ hn).1 h3, ‖frameColumn F κ 2 v‖ * ‖gradVec F h (κ v)‖⁻¹, ?_⟩
  rw [mul_smul, ← unitNormal, ← h4, smul_inv_smul₀ hn.ne']

end FurtherProofs.KuperbergFramed

end
