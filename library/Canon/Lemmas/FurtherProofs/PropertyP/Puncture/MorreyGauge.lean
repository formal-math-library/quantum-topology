/-
Gauges on balls in which the form satisfies the growth condition of Morrey's lemma.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Shell

/-!
# Gauges of Morrey's type

The growth condition for balls of all radii follows from that for small balls and a bound on the
whole ball.

## Main results

* `FurtherProofs.PropertyP.isMorreyGauge_of_growth`
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- The operator norm is bounded by the values on the basis vectors. -/
theorem norm_sq_le_sum_single {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] V) :
    ‖T‖ ^ 2 ≤ ∑ i, ‖T (EuclideanSpace.single i 1)‖ ^ 2 := by
  have h : ‖T‖ ≤ √(∑ i, ‖T (EuclideanSpace.single i 1)‖ ^ 2) := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun w => ?_
    have h1 : T w = ∑ i, w i • T (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w]
      simp
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
    rw [mul_comm, EuclideanSpace.norm_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _))

variable {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
  {u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} {D : Set (EuclideanSpace ℝ (Fin 4))}

theorem continuousOn_gaugeForm (hA : ContinuousOn A D) (hu : ContDiff ℝ ∞ u)
    (hu1 : ∀ x, ‖u x‖ = 1) : ContinuousOn (Local.gaugeForm u A) D := by
  have h0 (x) : u x ≠ 0 := norm_pos_iff.1 (by rw [hu1 x]; exact one_pos)
  have h1 : Continuous fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (u x)⁻¹ :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp (hu.continuous.inv₀ h0)
  have h2 : Continuous fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (u x) :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp hu.continuous
  exact h1.continuousOn.clm_comp ((h2.continuousOn.clm_comp hA).add
    (hu.continuous_fderiv (by simp)).continuousOn)

theorem contDiffOn_gaugeForm (hA : ContDiffOn ℝ ∞ A D) (hu : ContDiff ℝ ∞ u)
    (hu1 : ∀ x, ‖u x‖ = 1) : ContDiffOn ℝ ∞ (Local.gaugeForm u A) D := by
  have h0 (x) : u x ≠ 0 := norm_pos_iff.1 (by rw [hu1 x]; exact one_pos)
  have hinv : ContDiff ℝ ∞ fun x => (u x)⁻¹ := contDiff_iff_contDiffAt.2 fun x => by
    have h2 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => z⁻¹) (u x) := by
      simpa [Ring.inverse_eq_inv'] using
        contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (u x) (h0 x))
    exact h2.comp x hu.contDiffAt
  have h1 : ContDiff ℝ ∞ fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (u x)⁻¹ :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp hinv
  have h2 : ContDiff ℝ ∞ fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (u x) :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.comp hu
  exact h1.contDiffOn.clm_comp ((h2.contDiffOn.clm_comp hA).add
    (hu.fderiv_right (by simp)).contDiffOn)

/-- **Growth for small balls and a bound on the whole ball.** -/
theorem isMorreyGauge_of_growth {p : EuclideanSpace ℝ (Fin 4)} {r Q s₀ : ℝ}
    (hA : ContinuousOn A (closedBall p r)) (hu : ContDiff ℝ ∞ u) (hu1 : ∀ x, ‖u x‖ = 1)
    (hs₀ : 0 < s₀) (hs₀1 : s₀ ≤ 1) (hQ0 : 0 ≤ Q)
    (hQ : ∫ x in ball p r, ∑ i, ‖Local.gaugeForm u A x (EuclideanSpace.single i 1)‖ ^ 2 ≤ Q)
    (hg : ∀ x ∈ ball p r, ∀ s, 0 < s → s ≤ s₀ → ∫ y in ball p r ∩ ball x s,
      ∑ i, ‖Local.gaugeForm u A y (EuclideanSpace.single i 1)‖ ^ 2 ≤ Q * s ^ 3) :
    IsMorreyGauge A (ball p r) √(8 * Q / s₀ ^ 3) u := by
  refine ⟨hu.contDiffOn, fun x _ => hu1 x, fun x hx s hs => ?_⟩
  set w : EuclideanSpace ℝ (Fin 4) → ℝ := fun y =>
    ∑ i, ‖Local.gaugeForm u A y (EuclideanSpace.single i 1)‖ ^ 2 with hw
  have hw0 (y) : 0 ≤ w y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hwi : IntegrableOn w (ball p r) := by
    have h1 := continuousOn_gaugeForm hA hu hu1
    have h2 : ContinuousOn w (closedBall p r) := continuousOn_finsetSum _ fun i _ =>
      (h1.clm_apply continuousOn_const).norm.pow 2
    exact (h2.integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hS : MeasurableSet (ball p r ∩ closedBall x s) :=
    measurableSet_ball.inter measurableSet_closedBall
  have h1 : ∫⁻ y in ball p r ∩ closedBall x s, ‖leftCovDeriv A u y‖ₑ ^ 2 ≤
      ENNReal.ofReal (∫ y in ball p r ∩ closedBall x s, w y) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hwi.mono_set inter_subset_left)
      (ae_of_all _ hw0)]
    refine lintegral_mono fun y => ?_
    rw [← ofReal_norm, ← norm_gaugeForm (hu1 y), ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (norm_sq_le_sum_single _)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs3 : 0 < s ^ 3 := pow_pos hs.1 3
  have hs₀3 : 0 < s₀ ^ 3 := pow_pos hs₀ 3
  rw [Real.sq_sqrt (by positivity)]
  rcases le_or_gt (2 * s) s₀ with h | h
  · have h2 : ∫ y in ball p r ∩ closedBall x s, w y ≤ ∫ y in ball p r ∩ ball x (2 * s), w y := by
      refine setIntegral_mono_set (hwi.mono_set inter_subset_left) (ae_of_all _ hw0)
        (LE.le.eventuallyLE (inter_subset_inter_right _ ?_))
      exact closedBall_subset_ball (by linarith [hs.1])
    refine (h2.trans (hg x hx (2 * s) (by linarith [hs.1]) h)).trans ?_
    have h3 : 8 * Q ≤ 8 * Q / s₀ ^ 3 :=
      le_div_self (by positivity) hs₀3 (pow_le_one₀ hs₀.le hs₀1)
    have h4 := mul_le_mul_of_nonneg_right h3 hs3.le
    linarith
  · have h2 : ∫ y in ball p r ∩ closedBall x s, w y ≤ ∫ y in ball p r, w y :=
      setIntegral_mono_set hwi (ae_of_all _ hw0)
        (LE.le.eventuallyLE inter_subset_left)
    refine (h2.trans hQ).trans ?_
    have h3 : s₀ ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ hs₀.le h.le 3
    rw [div_mul_eq_mul_div, le_div_iff₀ hs₀3]
    have h4 := mul_le_mul_of_nonneg_left h3 hQ0
    linarith

end FurtherProofs.PropertyP
