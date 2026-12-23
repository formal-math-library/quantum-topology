/-
Cut-off functions on balls of Euclidean four-space and integrals over balls.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Hardy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cut-off functions on balls

## Main results

* `FurtherProofs.PropertyP.Local.exists_cutoff`: cut-off functions on balls with derivative
  bounded by the inverse of the radius.
* `FurtherProofs.PropertyP.Local.setIntegral_mul_le_sqrt`: the inequality of Cauchy and Schwarz.
-/

open MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Local

theorem pd_smul {χ : EuclideanSpace ℝ (Fin 4) → ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : EuclideanSpace ℝ (Fin 4) → F} {x : EuclideanSpace ℝ (Fin 4)}
    (hχ : DifferentiableAt ℝ χ x) (ha : DifferentiableAt ℝ a x) (i : Fin 4) :
    pd i (fun y => χ y • a y) x = pd i χ x • a x + χ x • pd i a x := by
  rw [pd, fderiv_fun_smul hχ ha]
  simp [pd, add_comm]

/-- Cut-off functions on balls with derivative bounded by the inverse of the radius. -/
theorem exists_cutoff {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : EuclideanSpace ℝ (Fin 4)) (ρ : ℝ), 0 < ρ →
      ∃ η : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ ball c (θ * ρ), η x = 1) ∧ tsupport η ⊆ ball c ρ ∧
        ∀ x, gradSq η x ≤ M / ρ ^ 2 := by
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨θ, (1 + θ) / 2, hθ, by linarith⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨M, hM⟩ := (hasCompactSupport_gradSq f.hasCompactSupport).exists_bound_of_continuous
    (continuous_gradSq (hf.of_le (by simp)))
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun c ρ hρ => ?_⟩
  set η : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => f (-(ρ⁻¹ • c) + ρ⁻¹ • x) with hη
  have harg : ∀ x, -(ρ⁻¹ • c) + ρ⁻¹ • x = ρ⁻¹ • (x - c) := fun x => by rw [smul_sub]; abel
  have hnorm : ∀ x, ‖-(ρ⁻¹ • c) + ρ⁻¹ • x‖ = ρ⁻¹ * dist x c := fun x => by
    rw [harg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), dist_eq_norm]
  have hsupp : tsupport η ⊆ closedBall c ((1 + θ) / 2 * ρ) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra h
    refine hx (f.zero_of_le_dist ?_)
    rw [dist_zero_right, hnorm, ← div_eq_inv_mul, le_div_iff₀ hρ]
    exact (not_le.1 h).le
  refine ⟨η, hf.comp (contDiff_const.add (contDiff_id.const_smul _)),
    (isCompact_closedBall c ((1 + θ) / 2 * ρ)).of_isClosed_subset (isClosed_tsupport η) hsupp,
    fun x => ⟨f.nonneg, f.le_one⟩, fun x hx => f.one_of_mem_closedBall ?_,
    hsupp.trans (closedBall_subset_ball (by nlinarith)), fun x => ?_⟩
  · rw [mem_closedBall, dist_zero_right, hnorm, ← div_eq_inv_mul, div_le_iff₀ hρ]
    exact (mem_ball.1 hx).le
  · have h0 : ∀ i, pd i η x = ρ⁻¹ • pd i f (-(ρ⁻¹ • c) + ρ⁻¹ • x) := fun i => by
      have h1 : HasFDerivAt η _ x := ((hf.differentiable (by simp) _).hasFDerivAt).comp x
        (((hasFDerivAt_id x).const_smul ρ⁻¹).const_add (-(ρ⁻¹ • c)))
      rw [pd, h1.fderiv]
      simp [pd]
    have h : gradSq η x = gradSq f (-(ρ⁻¹ • c) + ρ⁻¹ • x) / ρ ^ 2 := by
      simp only [gradSq, h0, norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, inv_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [h]
    gcongr
    exact (Real.le_norm_self _).trans (hM _)

/-- The product of a smooth function on an open set with a cut-off function supported there. -/
theorem contDiff_smul_of_tsupport_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : EuclideanSpace ℝ (Fin 4) → ℝ} {a : EuclideanSpace ℝ (Fin 4) → F}
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hχU : tsupport χ ⊆ U) (ha : ContDiffOn ℝ ∞ a U) : ContDiff ℝ ∞ fun x => χ x • a x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (ha.contDiffAt (hU.mem_nhds hx))
  · have h0 : (fun x => χ x • a x) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (hχU h)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- Continuous functions are integrable on balls. -/
theorem integrableOn_ball {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : Continuous f)
    (c : EuclideanSpace ℝ (Fin 4)) (ρ : ℝ) : IntegrableOn f (ball c ρ) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall

/-- The inequality of Cauchy and Schwarz for continuous functions on a measurable set. -/
theorem setIntegral_mul_le_sqrt {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : MeasurableSet U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : IntegrableOn (fun x => f x ^ 2) U) (hg2 : IntegrableOn (fun x => g x ^ 2) U) :
    ∫ x in U, f x * g x ≤ √(∫ x in U, f x ^ 2) * √(∫ x in U, g x ^ 2) := by
  have h : ∀ {h : EuclideanSpace ℝ (Fin 4) → ℝ}, ContinuousOn h U →
      IntegrableOn (fun x => h x ^ 2) U → MemLp h (ENNReal.ofReal 2) (volume.restrict U) :=
    fun {h} hh h2 => by
      rwa [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq (hh.aestronglyMeasurable hU)]
  have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hf0) (ae_of_all _ hg0) (h hf hf2) (h hg hg2)
  simpa [Real.sqrt_eq_rpow] using this

/-- The volume of a ball of `ℝ⁴`. -/
theorem volume_real_ball (c : EuclideanSpace ℝ (Fin 4)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball c ρ) = ρ ^ 4 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball _ _ hρ, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

end FurtherProofs.PropertyP.Local
