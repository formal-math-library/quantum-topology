/-
The disc potential of the mirror curve is the primitive of the logarithm of `V`.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirrorCurve
import Canon.Lemmas.TopologicalRecursion.Potential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The disc potential as a primitive

Near the point `(U, V) = (0, -1)` of the mirror curve there is a function `v` with `V = e^(-v)` and
`v 0 = -π i`. The disc potential `W` is the function with `W 0 = 0` and
`η W' (η) = -(v (η) - v 0)`.

## Main results

* `GromovWitten.TorusKnotBrane.exists_log_mirrorV`: the function `v`.
* `GromovWitten.TorusKnotBrane.eventuallyEq_diskPotential_iff`: the disc potential.
-/

noncomputable section

open Complex Filter MeasureTheory TopologicalRecursion
open scoped Topology

namespace TopologicalRecursion

variable {f g : ℂ → ℂ}

/-- In one variable the potential is the integral over a segment. -/
theorem potential_eq_segmentIntegral (f : ℂ → ℂ) (s : Fin 1 → ℂ) :
    potential (fun t => f (t 0)) s = segmentIntegral f (s 0) := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun t : ℝ => f ((t : ℂ) * s 0)) (Set.Icc 0 1)
  rw [potential, segmentIntegral, Fin.prod_univ_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← h]
  congr 3
  ext t
  simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_one]

/-- The value at the origin does not matter for the integral over a segment. -/
theorem segmentIntegral_congr (h : f =ᶠ[𝓝[≠] 0] g) :
    segmentIntegral f =ᶠ[𝓝 0] segmentIntegral g := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [Metric.ball_mem_nhds 0 hε] with z hz
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  refine congrArg (z * ·) (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_))
  rw [Set.uIoc_of_le zero_le_one] at ht
  refine hb (lt_of_le_of_lt ?_ hz) (mul_ne_zero (ofReal_ne_zero.2 ht.1.ne') h0)
  rw [dist_zero_right, dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
  exact mul_le_of_le_one_left (norm_nonneg z) ht.2

/-- The integral of a derivative over a segment. -/
theorem segmentIntegral_deriv (hf : AnalyticAt ℂ f 0) :
    segmentIntegral (deriv f) =ᶠ[𝓝 0] fun z => f z - f 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds 0 hε] with z hz
  exact ((forall_eq_mul_integral_iff (ψ := fun z => f z - f 0) hε fun z hz =>
    (hb hz).deriv.differentiableAt.differentiableWithinAt).2 ⟨fun z hz =>
      (hb hz).differentiableAt.hasDerivAt.sub_const _, sub_self _⟩ z hz).symm

end TopologicalRecursion

namespace GromovWitten.TorusKnotBrane

variable {P : ℤ} {Q : ℕ} {q : ℂ} {ρ v W : ℂ → ℂ}

/-- The coordinate `V` is holomorphic where `U` is small. -/
theorem analyticAt_mirrorV (q : ℂ) : AnalyticAt ℂ (mirrorV q) 0 :=
  (analyticAt_const.add analyticAt_id).neg.div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by simp)

/-- **The logarithm of `V`**: near `(U, V) = (0, -1)` there is a function `v` with `V = e^(-v)` and
`v = -π i` at this point. -/
theorem exists_log_mirrorV (hρ : IsMirrorCoordinate P Q q ρ) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 = -(Real.pi * I) ∧
      ∀ᶠ η in 𝓝 0, mirrorV q (ρ η) = exp (-v η) := by
  have h0 : mirrorV q (ρ 0) = -1 := by simp [mirrorV, hρ.2.2.1]
  have hV : AnalyticAt ℂ (fun η => mirrorV q (ρ η)) 0 :=
    AnalyticAt.fun_comp (by rw [hρ.2.2.1]; exact analyticAt_mirrorV q) hρ.2.1
  refine ⟨fun η => -(Real.pi * I) - log (-mirrorV q (ρ η)), ?_, by simp [h0], ?_⟩
  · exact analyticAt_const.sub (AnalyticAt.clog hV.neg (by simp [h0]))
  · filter_upwards [hV.continuousAt.eventually_ne (by simp [h0] : mirrorV q (ρ 0) ≠ 0)] with η hη
    rw [neg_sub, sub_neg_eq_add, exp_add, exp_log (neg_ne_zero.2 hη), exp_pi_mul_I]
    ring

/-- The disc potential is the integral of the quotient `(v (η) - v 0) / η`. -/
theorem diskPotential_eventuallyEq (hρ : IsMirrorCoordinate P Q q ρ) (hv : AnalyticAt ℂ v 0)
    (h : ∀ᶠ η in 𝓝 0, mirrorV q (ρ η) = exp (-v η)) :
    (fun η => diskPotential q ρ fun _ => η) =ᶠ[𝓝 0] segmentIntegral fun s => -dslope v 0 s := by
  have h1 : (fun t => logDeriv (mirrorV q) (ρ t) * deriv ρ t) =ᶠ[𝓝 0] deriv fun t => -v t := by
    have hV := (analyticAt_mirrorV q).eventually_analyticAt
    have ht : Tendsto ρ (𝓝 0) (𝓝 0) := by simpa [hρ.2.2.1] using hρ.2.1.continuousAt.tendsto
    filter_upwards [h, h.eventually_nhds, ht.eventually hV, hρ.2.1.eventually_analyticAt,
      hv.eventually_analyticAt] with t h₁ h₂ h₃ h₄ h₅
    have h₆ := (h₃.differentiableAt.hasDerivAt.comp t h₄.differentiableAt.hasDerivAt).unique
      ((h₅.differentiableAt.hasDerivAt.neg.cexp).congr_of_eventuallyEq h₂)
    rw [logDeriv_apply, div_mul_eq_mul_div, h₆, h₁, deriv.fun_neg, Pi.neg_apply,
      mul_div_cancel_left₀ _ (exp_ne_zero _)]
  have h2 := (segmentIntegral_congr (h1.filter_mono nhdsWithin_le_nhds)).trans
    (segmentIntegral_deriv hv.neg)
  have h3 : (fun s => -segmentIntegral (fun t => logDeriv (mirrorV q) (ρ t) * deriv ρ t) s / s)
      =ᶠ[𝓝[≠] 0] dslope v 0 := by
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs h0
    rw [hs, dslope_of_ne _ h0, slope_def_field, sub_zero]
    ring
  have h4 (η : ℂ) : diskPotential q ρ (fun _ => η) = -segmentIntegral
      (fun s => -segmentIntegral (fun t => logDeriv (mirrorV q) (ρ t) * deriv ρ t) s / s) η := by
    rw [diskPotential, ← potential_eq_segmentIntegral _ fun _ => η]
    simp only [← potential_eq_segmentIntegral (fun t => logDeriv (mirrorV q) (ρ t) * deriv ρ t)]
  filter_upwards [segmentIntegral_congr h3] with η hη
  rw [h4, hη]
  simp [segmentIntegral]

/-- **The disc potential** is the function `W` with `W 0 = 0` and `η W' (η) = -(v (η) - v 0)`, where
`V = e^(-v)`. -/
theorem eventuallyEq_diskPotential_iff (hρ : IsMirrorCoordinate P Q q ρ) (hv : AnalyticAt ℂ v 0)
    (h : ∀ᶠ η in 𝓝 0, mirrorV q (ρ η) = exp (-v η)) (hW : AnalyticAt ℂ W 0) :
    (W =ᶠ[𝓝 0] fun η => diskPotential q ρ fun _ => η) ↔
      W 0 = 0 ∧ ∀ᶠ η in 𝓝 0, η * deriv W η = -(v η - v 0) := by
  have hd : AnalyticAt ℂ (dslope v 0) 0 := by
    obtain ⟨p, hp⟩ := hv
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have key := diskPotential_eventuallyEq hρ hv h
  have hs (η : ℂ) : η * dslope v 0 η = v η - v 0 := by simpa using sub_smul_dslope v 0 η
  refine ⟨fun hE => ⟨hE.self_of_nhds.trans (key.self_of_nhds.trans (segmentIntegral_zero _)), ?_⟩,
    fun ⟨h0, hE⟩ => ?_⟩
  · filter_upwards [(hE.trans key).eventually_nhds, hasDerivAt_segmentIntegral hd.neg] with η h₁ h₂
    rw [(h₂.congr_of_eventuallyEq h₁).deriv, Pi.neg_apply, mul_neg, hs]
  · refine EventuallyEq.trans ?_ key.symm
    have h₁ : deriv W =ᶠ[𝓝[≠] 0] fun s => -dslope v 0 s := by
      filter_upwards [hE.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with η h₁ h₂
      refine mul_left_cancel₀ (show η ≠ 0 from h₂) ?_
      rw [h₁, mul_neg, hs]
    filter_upwards [segmentIntegral_congr h₁, segmentIntegral_deriv hW] with η h₂ h₃
    rw [← h₂, h₃, h0, sub_zero]

end GromovWitten.TorusKnotBrane

end
