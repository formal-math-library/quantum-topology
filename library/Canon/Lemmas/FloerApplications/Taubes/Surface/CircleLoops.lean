/-
Functions on the circle of length one as loops.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopNorm
import Canon.Lemmas.FloerApplications.Taubes.Surface.CircularEnds
import Canon.Lemmas.Manifold.CircleCompExp
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.VolumeInCoordinates

/-!
# The circle of length one

The smooth functions on the circle of length one are the smooth loops of period one in the plane.

## Main definition

* `FarFloer.Taubes.sectionLoop`: functions on the circle as loops.

## Main results

* `FarFloer.Taubes.integral_circleMetric`: integrals over the circle.
* `FarFloer.Taubes.isParallel_circleMetric`: the unit vector field is parallel.
-/

open Complex EmbeddedContact.Ends Function Manifold MeasureTheory Module Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

private theorem hasMFDerivAt_exp (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1)
    (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t (ContinuousLinearMap.toSpanSingleton ℝ
      (circleMetric.frame 0 (Circle.exp (2 * Real.pi * t)))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).const_mul (2 * Real.pi)).hasMFDerivAt
  have h2 := (mdifferentiableAt_circleExp (2 * Real.pi * t)).hasMFDerivAt.comp t h1
  have h3 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * t)) ∘L
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.toSpanSingleton ℝ
        (circleMetric.frame 0 (Circle.exp (2 * Real.pi * t))) := by
    refine ContinuousLinearMap.ext_ring ?_
    refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * t))
      (mul_one (2 * Real.pi))) ((mfderiv_circleExp_apply _ _).trans ?_)
    refine Eq.trans ?_ (one_smul ℝ _).symm
    exact congrArg ((2 * Real.pi) • ·) (circleRotationField_circleExp _).symm
  exact h3 ▸ h2

/-- **The unit vector field is parallel.** -/
theorem isParallel_circleMetric : circleMetric.IsParallel where
  turn _ := rfl
  connection {k z} _ i := by
    ext a b
    have h := circleMetric.connection_swap k i a b z
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0] at h ⊢
    simpa [self_eq_neg] using h

private theorem periodic_exp : Periodic (fun t : ℝ => Circle.exp (2 * Real.pi * t)) 1 := fun t => by
  simp only [mul_add, mul_one]
  exact Circle.periodic_exp _

private theorem exists_exp_eq (z : Circle) :
    ∃ t ∈ Ioc (0 : ℝ) 1, Circle.exp (2 * Real.pi * t) = z := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t, ht, h⟩ := periodic_exp.exists_mem_Ioc one_pos (s / (2 * Real.pi)) 0
  rw [zero_add] at ht
  refine ⟨t, ht, h.symm.trans (congrArg Circle.exp ?_)⟩
  field_simp

private theorem continuous_exp : Continuous fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

/-- **Integrals over the circle.** -/
theorem integral_circleMetric {f : Circle → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂circleMetric.volume = ∫ t in (0 : ℝ)..1, f (Circle.exp (2 * Real.pi * t)) := by
  let Φ (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)
  have h1 : circleMetric.volume = (volume.restrict (Ioc (0 : ℝ) 1)).map Φ := by
    refine Measure.ext fun S hS => ?_
    have h2 := circleMetric.setLIntegral_image (k := ()) (S := Ioc (0 : ℝ) 1) volume
      (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis (Φ := Φ)
      measurableSet_Ioc (fun s hs t ht h => ?_) (fun _ _ => mem_univ _)
      (fun t _ => (hasMFDerivAt_exp t).mdifferentiableAt) (fun t _ i => ?_) (S.indicator 1)
    · have h3 : Φ '' Ioc 0 1 = univ := eq_univ_of_forall exists_exp_eq
      have h4 : volume (parallelepiped (OrthonormalBasis.singleton (Fin 1) ℝ)) = 1 := by
        rcases parallelepiped_orthonormalBasis_one_dim (OrthonormalBasis.singleton (Fin 1) ℝ) with
          h | h <;> exact (congrArg volume h).trans (by simp)
      rw [h3, setLIntegral_univ, lintegral_indicator_one hS, OrthonormalBasis.coe_toBasis, h4,
        inv_one, one_mul] at h2
      rw [h2, Measure.map_apply continuous_exp.measurable hS,
        ← lintegral_indicator_one (continuous_exp.measurable hS)]
      rfl
    · refine mul_left_cancel₀ Real.two_pi_pos.ne' (Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi)
        (by simp) ⟨?_, ?_⟩ ⟨?_, ?_⟩ h)
      · exact mul_pos Real.two_pi_pos hs.1
      · exact mul_le_of_le_one_right Real.two_pi_pos.le hs.2
      · exact mul_pos Real.two_pi_pos ht.1
      · exact mul_le_of_le_one_right Real.two_pi_pos.le ht.2
    · rw [(hasMFDerivAt_exp t).mfderiv, Subsingleton.elim i 0]
      have h4 : circleMetric.gauge () 0 (Φ t) = circleMetric.frame 0 (Φ t) :=
        (Fin.sum_univ_one _).trans (one_smul ℝ _)
      rw [h4, OrthonormalBasis.coe_toBasis, OrthonormalBasis.singleton_apply]
      exact one_smul ℝ _
  rw [h1, integral_map continuous_exp.aemeasurable hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le zero_le_one]

private theorem apply_arg_exp (f : loops) (t : ℝ) :
    (f : ℝ → ℂ) (arg (Circle.exp t) / (2 * Real.pi)) = (f : ℝ → ℂ) (t / (2 * Real.pi)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  have h := (periodic_loop f).int_mul m (t / (2 * Real.pi))
  rw [mul_one] at h
  rw [hm, ← h]
  field_simp

/-- **The smooth functions on the circle are loops.** -/
def sectionLoop : SmoothSection circleBundle ≃ₗᵢ[ℝ] loops :=
  .ofSurjective
    { toFun u := ⟨fun t => u (Circle.exp (2 * Real.pi * t)),
        ((MetricBundle.isSmooth_trivial.1 u.isSmooth).comp (contMDiff_circleExp.comp
          (contDiff_const.mul contDiff_id).contMDiff)).contDiff, fun t =>
            congrArg u (periodic_exp t)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' u := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [norm_sq_eq_integral, ← real_inner_self_eq_norm_sq u, SmoothSection.inner_def,
          integral_circleMetric]
        · simp
        · have h := (MetricBundle.isSmooth_trivial.1 u.isSmooth).continuous
          exact h.inner h }
    fun f => ⟨.mk _ (fun z => (f : ℝ → ℂ) (arg z / (2 * Real.pi)))
      (MetricBundle.isSmooth_trivial.2 (contMDiff_circle_of_contDiff_comp_exp (by
        simp only [apply_arg_exp]
        exact (contDiff_loop f).comp (contDiff_id.div_const _)))), Subtype.ext (funext fun t =>
          (apply_arg_exp f _).trans (congrArg (f : ℝ → ℂ) (by field_simp)))⟩

theorem sectionLoop_apply (u : SmoothSection circleBundle) (t : ℝ) :
    (sectionLoop u : ℝ → ℂ) t = u (Circle.exp (2 * Real.pi * t)) := rfl

/-- **The derivative along the unit vector field.** -/
theorem loopDeriv_sectionLoop (u : SmoothSection circleBundle) (t : ℝ) :
    (loopDeriv (sectionLoop u) : ℝ → ℂ) t =
      circleBundle.deriv 0 u (Circle.exp (2 * Real.pi * t)) := by
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) u (Circle.exp (2 * Real.pi * t)) :=
    (MetricBundle.isSmooth_trivial.1 u.isSmooth).mdifferentiableAt (by simp)
  have h2 : HasFDerivAt (sectionLoop u : ℝ → ℂ) ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) u
      (Circle.exp (2 * Real.pi * t)) ∘L .toSpanSingleton ℝ (circleMetric.frame 0
        (Circle.exp (2 * Real.pi * t))) : ℝ →L[ℝ] ℂ)) t :=
    (h1.hasMFDerivAt.comp t (hasMFDerivAt_exp t)).hasFDerivAt
  exact h2.hasDerivAt.deriv.trans ((congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) u
    (Circle.exp (2 * Real.pi * t))) (one_smul ℝ _)).trans (MetricBundle.deriv_trivial 0 u _).symm)

end FarFloer.Taubes
