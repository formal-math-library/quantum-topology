/-
Coulomb gauges on the five balls about a puncture.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Fill

/-!
# Gauges on the five balls

## Main results

* `FurtherProofs.PropertyP.exists_vertexGauge`: a form with small curvature off a puncture, with
  bounded self-dual part, has gauges on the five balls in which it satisfies the growth condition of
  Morrey's lemma and is small in `L⁵`.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Quaternion Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- The radius of the balls on which the gauges are taken. -/
private def outerRadius : ℝ := 9985 / 10000

private theorem mem_closedBall_outerRadius {i : Option (Fin 4)} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closedBall (vertex i) outerRadius) : 1 / 1000 < ‖x‖ ∧ ‖x‖ < 2 := by
  have h1 := mem_closedBall.1 hx
  have h2 := norm_vertex i
  rw [dist_eq_norm, outerRadius] at h1
  have h3 := norm_sub_norm_le (vertex i) x
  have h4 := norm_sub_norm_le x (vertex i)
  rw [norm_sub_rev] at h3
  constructor <;> linarith

/-- **Gauges on the five balls** for a form with small curvature and bounded self-dual part. -/
theorem exists_vertexGauge : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]} {Λ E : ℝ},
    (∀ x, 1 / 1000 < ‖x‖ → ‖x‖ < 2 → ContDiffAt ℝ ∞ A x ∧ ∀ w, (A x w).re = 0) →
    0 ≤ E → E ≤ ε →
    ∫⁻ x in {x | 1 / 1000 < ‖x‖ ∧ ‖x‖ < 2}, ENNReal.ofReal (curvatureSq A x) ≤ ENNReal.ofReal E →
    (∀ x, 1 / 1000 < ‖x‖ → ‖x‖ < 2 → selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
    ∀ i, ∃ u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ],
      IsMorreyGauge A (vertexBall i) (C * √(E + Λ ^ 2)) u ∧
      ∫⁻ x in vertexBall i, ‖Local.gaugeForm u A x‖ₑ ^ 5 ≤
        ENNReal.ofReal (C * (E + Λ ^ 2) ^ (5 / 2 : ℝ)) := by
  obtain ⟨ε, C₁, hε, hC₁, hgauge⟩ :=
    Local.exists_coulomb_gauge_growth (θ := 1 / 2000) (by norm_num)
  obtain ⟨C₂, hC₂, hfifth⟩ := exists_lintegral_pow_five_le isDiracSymbol_deformationSymbol
    (r := 998 / 1000) (R := outerRadius) (by norm_num) (by norm_num [outerRadius])
  set s₀ : ℝ := 1 / 2000 * outerRadius / 8 with hs₀
  have hs₀0 : 0 < s₀ := by norm_num [hs₀, outerRadius]
  have hs₀1 : s₀ ≤ 1 := by norm_num [hs₀, outerRadius]
  refine ⟨ε, √(16 * C₁ / s₀ ^ 3) + C₂ * (4 * C₁ + C₁ / s₀) ^ (5 / 2 : ℝ), hε, by positivity, ?_⟩
  intro A Λ E hA hE0 hE hcurv hsd i
  set p := vertex i with hp
  have hR : 0 < outerRadius := by norm_num [outerRadius]
  have hA' {x} (hx : x ∈ closedBall p outerRadius) := hA x (mem_closedBall_outerRadius hx).1
    (mem_closedBall_outerRadius hx).2
  have hAc : ContDiffOn ℝ ∞ A (closedBall p outerRadius) := fun x hx => (hA' hx).1.contDiffWithinAt
  have hE' : ∫ x in ball p outerRadius, curvatureSq A x ≤ E := by
    have h1 : ContinuousOn (curvatureSq A) (closedBall p outerRadius) := fun x hx =>
      (continuousAt_curvatureSq (hA' hx).1).continuousWithinAt
    have h2 : IntegrableOn (curvatureSq A) (ball p outerRadius) :=
      (h1.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    rw [← ENNReal.ofReal_le_ofReal_iff hE0,
      ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ (curvatureSq_nonneg A))]
    exact (lintegral_mono_set fun x hx =>
      mem_closedBall_outerRadius (ball_subset_closedBall hx)).trans hcurv
  obtain ⟨u, hu, hu1, -, hbd, hgrow⟩ := hgauge A p outerRadius hR hAc (fun x hx => (hA' hx).2)
    (hE'.trans hE)
  set f : EuclideanSpace ℝ (Fin 4) → FormSpace := fun x => Local.components (Local.gaugeForm u A x)
    with hf
  have hfs : ContDiffOn ℝ ∞ f (closedBall p outerRadius) :=
    Local.components.contDiff.comp_contDiffOn (contDiffOn_gaugeForm hAc hu hu1)
  have hi1 : IntegrableOn (fun x => ‖f x‖ ^ 2) (ball p outerRadius) :=
    ((hfs.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hi2 : IntegrableOn (Local.gradSq f) (ball p outerRadius) :=
    Local.integrableOn_gradSq hR (hfs.of_le (by simp))
  have hi3 : IntegrableOn (fun x => ‖f x‖ ^ 2 + Local.gradSq f x) (ball p outerRadius) :=
    hi1.add hi2
  set Q := E + Λ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hN : ∫ x in ball p outerRadius, (‖f x‖ ^ 2 + Local.gradSq f x) ≤ C₁ * Q := by
    have h1 : ∫ x in ball p outerRadius, (‖f x‖ ^ 2 + Local.gradSq f x) ≤
        ∫ x in ball p outerRadius, ((outerRadius ^ 2)⁻¹ * ‖f x‖ ^ 2 + Local.gradSq f x) := by
      refine integral_mono (hi1.add hi2) ((hi1.const_mul _).add hi2) fun x => ?_
      exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg _)
        (by norm_num [outerRadius])) _
    refine h1.trans (hbd.trans ?_)
    gcongr
    exact hE'.trans (le_add_of_nonneg_right (sq_nonneg Λ))
  have hsub (x) (hx : x ∈ ball p (998 / 1000)) :
      ball x (1 / 2000 * outerRadius) ⊆ ball p outerRadius := by
    refine ball_subset_ball' ?_
    have := mem_ball.1 hx
    norm_num [outerRadius]
    linarith
  have hg (x) (hx : x ∈ ball p (998 / 1000)) (s : ℝ) (hs : 0 < s) (hs' : s ≤ s₀) :
      ∫ y in ball x s, ‖f y‖ ^ 2 ≤ 2 * C₁ * Q * s ^ 3 ∧
        ∫ y in ball x s, Local.gradSq f y ≤ 2 * C₁ * Q * s := by
    obtain ⟨h1, h2⟩ := hgrow x Λ s (hsub x hx) (fun y hy => hsd y
      (mem_closedBall_outerRadius (ball_subset_closedBall (hsub x hx hy))).1
      (mem_closedBall_outerRadius (ball_subset_closedBall (hsub x hx hy))).2) hs hs'
    have h3 : (∫ x in ball p outerRadius, curvatureSq A x) + Λ ^ 2 * outerRadius ^ 4 ≤ Q := by
      refine add_le_add hE' (mul_le_of_le_one_right (sq_nonneg Λ) ?_)
      norm_num [outerRadius]
    have h4 (t : ℝ) (ht : 0 ≤ t) : C₁ * t / outerRadius *
        ((∫ x in ball p outerRadius, curvatureSq A x) + Λ ^ 2 * outerRadius ^ 4) ≤
          2 * C₁ * Q * t := by
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      have h5 : 0 ≤ C₁ * t * Q := by positivity
      rw [outerRadius]
      linarith
    exact ⟨h1.trans (h4 _ (by positivity)), h2.trans (h4 _ hs.le)⟩
  have hsub' {x} (hx : x ∈ ball p (998 / 1000)) {s : ℝ} (hs : s ≤ s₀) :
      ball x s ⊆ ball p outerRadius :=
    (ball_subset_ball (by linarith)).trans (hsub x hx)
  have hf0 (x) : 0 ≤ ‖f x‖ ^ 2 + Local.gradSq f x :=
    add_nonneg (sq_nonneg _) (Local.gradSq_nonneg _ _)
  have hCQ : 0 ≤ C₁ * Q := by positivity
  refine ⟨u, ?_, ?_⟩
  · have hw (x) : ∑ i, ‖Local.gaugeForm u A x (EuclideanSpace.single i 1)‖ ^ 2 = ‖f x‖ ^ 2 :=
      (Local.norm_sq_components _).symm
    have h1 := isMorreyGauge_of_growth (A := A) (p := p) (r := 998 / 1000) (Q := 2 * C₁ * Q)
      (hAc.continuousOn.mono (closedBall_subset_closedBall (by norm_num [outerRadius]))) hu hu1
      hs₀0 hs₀1 (by positivity) ?_ fun x hx s hs hs' => ?_
    · refine h1.of_le (by positivity) ?_
      have h2 : √(8 * (2 * C₁ * Q) / s₀ ^ 3) = √(16 * C₁ / s₀ ^ 3) * √Q := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        ring
      rw [h2]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · simp only [hw]
      calc ∫ x in ball p (998 / 1000), ‖f x‖ ^ 2 ≤ ∫ x in ball p outerRadius, ‖f x‖ ^ 2 :=
            setIntegral_mono_set hi1 (ae_of_all _ fun x => sq_nonneg _)
              (ball_subset_ball (by norm_num [outerRadius])).eventuallyLE
        _ ≤ ∫ x in ball p outerRadius, (‖f x‖ ^ 2 + Local.gradSq f x) :=
            integral_mono hi1 hi3 fun x => le_add_of_nonneg_right (Local.gradSq_nonneg _ _)
        _ ≤ 2 * C₁ * Q := by linarith
    · simp only [hw]
      exact (setIntegral_mono_set (hi1.mono_set (hsub' hx hs')) (ae_of_all _ fun x => sq_nonneg _)
        inter_subset_right.eventuallyLE).trans (hg x hx s hs hs').1
  · have hCs : 0 ≤ C₁ / s₀ * Q := by positivity
    have h1 := hfifth (f := f) (c := p) (Q := (4 * C₁ + C₁ / s₀) * Q)
      ((hfs.mono ball_subset_closedBall).of_le (by simp)) (by positivity) hi3
      (hN.trans (by linarith)) fun x hx s hs => ?_
    · calc ∫⁻ x in vertexBall i, ‖Local.gaugeForm u A x‖ₑ ^ 5
          ≤ ∫⁻ x in ball p (998 / 1000), ‖f x‖ₑ ^ 5 := by
            refine lintegral_mono fun x => ?_
            gcongr
            rw [enorm_le_iff_norm_le, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hf,
              Local.norm_sq_components]
            exact norm_sq_le_sum_single _
        _ ≤ _ := h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.mul_rpow (by positivity) hQ0, ← mul_assoc]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    · rcases le_or_gt s s₀ with h | h
      · obtain ⟨h2, h3⟩ := hg x hx s hs.1 h
        have h4 : ∫ y in ball p outerRadius ∩ ball x s, (‖f y‖ ^ 2 + Local.gradSq f y) ≤
            ∫ y in ball x s, (‖f y‖ ^ 2 + Local.gradSq f y) :=
          setIntegral_mono_set (hi3.mono_set (hsub' hx h)) (ae_of_all _ hf0)
            inter_subset_right.eventuallyLE
        refine h4.trans ?_
        rw [integral_add (hi1.mono_set (hsub' hx h)) (hi2.mono_set (hsub' hx h))]
        have h5 : s ^ 3 ≤ s := by
          have := pow_le_pow_of_le_one hs.1.le hs.2.le (show 1 ≤ 3 by norm_num)
          rwa [pow_one] at this
        have h6 := mul_le_mul_of_nonneg_left h5 hCQ
        have h7 := mul_nonneg hCs hs.1.le
        linarith
      · have h2 : ∫ y in ball p outerRadius ∩ ball x s, (‖f y‖ ^ 2 + Local.gradSq f y) ≤
            ∫ y in ball p outerRadius, (‖f y‖ ^ 2 + Local.gradSq f y) :=
          setIntegral_mono_set hi3 (ae_of_all _ hf0) inter_subset_left.eventuallyLE
        have h3 : C₁ * Q ≤ C₁ / s₀ * Q * s := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hs₀0]
          exact mul_le_mul_of_nonneg_left h.le hCQ
        have h4 := mul_nonneg hCQ hs.1.le
        refine (h2.trans hN).trans ?_
        linarith

end FurtherProofs.PropertyP
