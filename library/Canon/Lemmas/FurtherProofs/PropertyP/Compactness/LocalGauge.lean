/-
Gauges of connection forms on balls with growth conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.GoodGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.FifthPower
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.MorreyGauge

/-!
# Gauges on balls with growth conditions

A connection form with small energy on a ball has a gauge in which the form and its derivatives are
bounded by the energy. Near points where the self-dual curvature is bounded, the form satisfies the
growth condition of Morrey's lemma and is in `L⁵`.

## Main results

* `FurtherProofs.PropertyP.exists_local_gauge`
-/

open MeasureTheory Metric Set
open scoped ContDiff Quaternion ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- The growth condition with a larger constant. -/
theorem IsMorreyGauge.of_le {A : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {D : Set E₄} {K K' : ℝ} {u : E₄ → ℍ[ℝ]}
    (h : IsMorreyGauge A D K u) (hK : 0 ≤ K) (hKK' : K ≤ K') : IsMorreyGauge A D K' u :=
  ⟨h.contDiffOn, h.norm_eq_one, fun x hx s hs => (h.growth x hx s hs).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK hKK' 2)
      (pow_nonneg hs.1.le 3)))⟩

/-- The square norm of a function and its derivatives, without the scale of the ball. -/
theorem integral_sq_add_gradSq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : E₄ → V}
    {R : ℝ} (hR : 0 < R) (hi : IntegrableOn (fun x => ‖a x‖ ^ 2) (ball 0 R))
    (hg : IntegrableOn (gradSq a) (ball 0 R)) : ∫ x in ball 0 R, (‖a x‖ ^ 2 + gradSq a x) ≤
      (R ^ 2 + 1) * ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a x‖ ^ 2 + gradSq a x) := by
  rw [← integral_const_mul]
  refine integral_mono (hi.add hg) (((hi.const_mul _).add hg).const_mul _) fun x => ?_
  have h1 : (R ^ 2 + 1) * ((R ^ 2)⁻¹ * ‖a x‖ ^ 2) = ‖a x‖ ^ 2 + (R ^ 2)⁻¹ * ‖a x‖ ^ 2 := by
    field_simp
  have h2 : 0 ≤ (R ^ 2)⁻¹ * ‖a x‖ ^ 2 := by positivity
  have h3 : 0 ≤ R ^ 2 * gradSq a x := mul_nonneg (sq_nonneg R) (gradSq_nonneg a x)
  linarith

/-- **Local gauges.**  A connection form with small curvature on a ball has a gauge in which the
form and its derivatives are bounded by the curvature.  Near points where the self-dual curvature is
bounded, up to a small multiple of the curvature, it satisfies the growth condition of Morrey's
lemma and is in `L⁵`. -/
theorem exists_local_gauge {θ : ℝ} (hθ : 0 < θ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ R Λ : ℝ, 0 < R → ∃ K : ℝ, 0 ≤ K ∧ ∀ A : E₄ → E₄ →L[ℝ] ℍ[ℝ],
      ContDiffOn ℝ ∞ A (closedBall 0 R) → (∀ x ∈ closedBall 0 R, ∀ v, (A x v).re = 0) →
      ∫ x in ball 0 R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ^ 2 ≤ ε →
      ∃ u : E₄ → ℍ[ℝ], ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖components (gaugeForm u A x)‖ ^ 2 +
            gradSq (fun y => components (gaugeForm u A y)) x) ≤
          C * ∫ x in ball 0 R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ^ 2 ∧
        ∀ x₀ : E₄, ball x₀ (2 * θ * R) ⊆ ball 0 R →
          (∀ x ∈ ball x₀ (2 * θ * R), ∑ i, ‖selfDual (fun j l => formCurvature A x
            (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i‖ ^ 2 ≤ Λ ^ 2 +
              ε * ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖ ^ 2) →
          IsMorreyGauge A (ball x₀ (θ * R)) K u ∧
            ∫⁻ x in ball x₀ (θ * R / 2), ‖components (gaugeForm u A x)‖ₑ ^ 5 ≤
              ENNReal.ofReal K := by
  obtain ⟨ε, C, hε, hC, hgood⟩ := exists_coulomb_gauge_growth hθ
  refine ⟨ε, C, hε, hC, fun R Λ hR => ?_⟩
  have hθR : 0 < θ * R := by positivity
  obtain ⟨C₅, hC₅, h5⟩ := exists_lintegral_pow_five_le isDiracSymbol_deformationSymbol
    (half_pos hθR) (half_lt_self hθR)
  -- the constants
  set s₀ := min 1 (θ * R / 8) with hs₀
  have hs₀0 : 0 < s₀ := lt_min one_pos (by positivity)
  set N := ε + Λ ^ 2 * R ^ 4 with hN
  have hN0 : 0 ≤ N := by positivity
  set Q := (C * (R ^ 2 + 1) * ε + C / R * N * (1 + 1)) / s₀ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨√(8 * Q / s₀ ^ 3) + C₅ * Q ^ (5 / 2 : ℝ), by positivity, fun A hA hre hE => ?_⟩
  obtain ⟨u, hu, hu1, -, hbd, hgrow⟩ := hgood A 0 R hR hA hre hE
  refine ⟨u, hu, hu1, hbd, fun x₀ hsub hSD => ?_⟩
  set E := ∫ x in ball 0 R, ∑ i, ∑ j, ‖formCurvature A x (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)‖ ^ 2
  set a : E₄ → FormSpace := fun x => components (gaugeForm u A x) with ha
  have hasm : ContDiffOn ℝ ∞ a (closedBall 0 R) :=
    components.contDiff.comp_contDiffOn (contDiffOn_gaugeForm hA hu hu1)
  have hi : IntegrableOn (fun x => ‖a x‖ ^ 2) (ball 0 R) :=
    ((hasm.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hg : IntegrableOn (gradSq a) (ball 0 R) := integrableOn_gradSq hR (hasm.of_le (by simp))
  have hD : closedBall x₀ (θ * R) ⊆ ball 0 R :=
    (closedBall_subset_ball (by linarith)).trans hsub
  have hDb : ball x₀ (θ * R) ⊆ ball 0 R := ball_subset_closedBall.trans hD
  have hg0 : ∀ x, 0 ≤ gradSq a x := gradSq_nonneg a
  -- the whole ball
  have htot : ∫ x in ball x₀ (θ * R), (‖a x‖ ^ 2 + gradSq a x) ≤ C * (R ^ 2 + 1) * ε := by
    calc ∫ x in ball x₀ (θ * R), (‖a x‖ ^ 2 + gradSq a x)
        ≤ ∫ x in ball 0 R, (‖a x‖ ^ 2 + gradSq a x) :=
          setIntegral_mono_set (hi.add hg) (ae_of_all _ fun x => add_nonneg (sq_nonneg _) (hg0 x))
            hDb.eventuallyLE
      _ ≤ (R ^ 2 + 1) * (C * ε) := (integral_sq_add_gradSq_le hR hi hg).trans (by
          gcongr
          exact hbd.trans (by gcongr))
      _ = _ := by ring
  -- small balls
  have hsmall : ∀ x ∈ ball x₀ (θ * R), ∀ s, 0 < s → s ≤ s₀ →
      ∫ y in ball x₀ (θ * R) ∩ ball x s, ‖a y‖ ^ 2 ≤ C / R * N * s ^ 3 ∧
        ∫ y in ball x₀ (θ * R) ∩ ball x s, gradSq a y ≤ C / R * N * s := by
    intro x hx s hs hss
    have hxsub : ball x (θ * R) ⊆ ball x₀ (2 * θ * R) :=
      ball_subset_ball' (by linarith [mem_ball.1 hx])
    obtain ⟨h1, h2⟩ := hgrow x Λ s (hxsub.trans hsub) (fun y hy => hSD y (hxsub hy)) hs
      (hss.trans (min_le_right _ _))
    have hxs : ball x s ⊆ ball 0 R := (ball_subset_ball (by
      linarith [hss.trans (min_le_right _ _)])).trans (hxsub.trans hsub)
    have h3 : E + Λ ^ 2 * R ^ 4 ≤ N := by linarith
    constructor
    · refine (setIntegral_mono_set (hi.mono_set hxs) (ae_of_all _ fun y => sq_nonneg _)
        inter_subset_right.eventuallyLE).trans (h1.trans ?_)
      calc _ ≤ C * s ^ 3 / R * N := by gcongr
        _ = _ := by ring
    · refine (setIntegral_mono_set (hg.mono_set hxs) (ae_of_all _ hg0)
        inter_subset_right.eventuallyLE).trans (h2.trans ?_)
      calc _ ≤ C * s / R * N := by gcongr
        _ = _ := by ring
  have hQ1 : C * (R ^ 2 + 1) * ε ≤ Q * s₀ := by
    rw [hQ, div_mul_cancel₀ _ hs₀0.ne']
    exact le_add_of_nonneg_right (by positivity)
  have hQ2 : C / R * N * (1 + 1) ≤ Q * s₀ := by
    rw [hQ, div_mul_cancel₀ _ hs₀0.ne']
    exact le_add_of_nonneg_left (by positivity)
  have hs₀1 : s₀ ≤ 1 := min_le_left _ _
  have hQs : Q * s₀ ≤ Q := mul_le_of_le_one_right hQ0 hs₀1
  have hP0 : 0 ≤ C / R * N := by positivity
  constructor
  · refine (isMorreyGauge_of_growth (hA.continuousOn.mono (hD.trans ball_subset_closedBall)) hu hu1
      hs₀0 hs₀1 hQ0 ?_ fun x hx s hs hss => ?_).of_le (Real.sqrt_nonneg _)
        (le_add_of_nonneg_right (by positivity))
    · simp only [← norm_sq_components]
      refine le_trans ?_ (htot.trans (hQ1.trans hQs))
      exact integral_mono (hi.mono_set hDb) ((hi.add hg).mono_set hDb)
        fun x => le_add_of_nonneg_right (hg0 x)
    · simp only [← norm_sq_components]
      refine (hsmall x hx s hs hss).1.trans ?_
      gcongr
      linarith
  · refine (h5 (f := a) (c := x₀) (hasm.mono (hDb.trans ball_subset_closedBall) |>.of_le (by simp))
      hQ0 ((hi.add hg).mono_set hDb) (htot.trans (hQ1.trans hQs)) fun x hx s hs => ?_).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
    have hx' : x ∈ ball x₀ (θ * R) := ball_subset_ball (by linarith) hx
    rcases le_or_gt s s₀ with h | h
    · obtain ⟨h1, h2⟩ := hsmall x hx' s hs.1 h
      have h3 : s ^ 3 ≤ s := by
        have := pow_le_one₀ (n := 2) hs.1.le hs.2.le
        nlinarith [hs.1]
      have hsub' : ball x₀ (θ * R) ∩ ball x s ⊆ ball 0 R := inter_subset_left.trans hDb
      have h4 := integral_add (hi.mono_set hsub') (hg.mono_set hsub')
      refine h4.trans_le ((add_le_add h1 h2).trans ?_)
      have h5 := mul_le_mul_of_nonneg_left h3 hP0
      have h6 := mul_le_mul_of_nonneg_right (hQ2.trans hQs) hs.1.le
      linarith
    · refine (setIntegral_mono_set ((hi.add hg).mono_set hDb) (ae_of_all _ fun x =>
        add_nonneg (sq_nonneg _) (hg0 x)) inter_subset_left.eventuallyLE).trans
          (htot.trans (hQ1.trans ?_))
      gcongr

end FurtherProofs.PropertyP
