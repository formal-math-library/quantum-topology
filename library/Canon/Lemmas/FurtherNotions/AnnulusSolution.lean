/-
The annulus potential of a torus-knot brane is determined by its equation.
-/
import Canon.Lemmas.FurtherNotions.AnnulusForm

/-!
# The equation that determines the annulus potential

The annulus potential of the mirror curve of a torus-knot brane is, near the origin, the only
continuous solution `W` of `(η₁ ∂₁ + η₂ ∂₂) W = Q ∫∫ C` that vanishes at the origin.

## Main result

* `FurtherNotions.AnnulusForm.eventuallyEq_annulusPotential_iff`
-/

noncomputable section

namespace FurtherNotions.AnnulusForm

open Filter GromovWitten.TorusKnotBrane TopologicalRecursion FurtherTheory.TorusKnotBrane Set
open scoped Topology

/-- A function near the origin of the plane is zero if it does not change along scalings and tends
to zero there. -/
theorem eventually_eq_zero_of_hasDerivAt_scaling {D : (Fin 2 → ℂ) → ℂ}
    (h0 : ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ),
      Tendsto (fun s : ℝ => D fun i => s * η i) (𝓝[>] 0) (𝓝 0))
    (hD : ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), HasDerivAt (fun s : ℂ => D fun i => s * η i) 0 1) :
    ∀ᶠ η in 𝓝 0, D η = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hD
  filter_upwards [h0, Metric.ball_mem_nhds 0 hr] with η h1 h2
  have key (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      HasDerivAt (fun s : ℝ => D fun i => s * η i) 0 t := by
    have h3 := hball (y := fun i => (t : ℂ) * η i) (by
      rw [dist_zero_right]
      refine lt_of_le_of_lt (norm_smul_le (t : ℂ) η) ?_
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (mul_le_of_le_one_left (norm_nonneg η) ht1).trans_lt (mem_ball_zero_iff.1 h2))
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    rw [← div_self ht'] at h3
    have h4 := HasDerivAt.comp (h := fun s : ℂ => s / t) (t : ℂ) h3
      ((hasDerivAt_id (t : ℂ)).div_const (t : ℂ))
    rw [zero_mul] at h4
    have h5 : (fun s : ℂ => D fun i => s * η i) =
        (fun s => D fun i => s * (t * η i)) ∘ (· / (t : ℂ)) :=
      funext fun s => congrArg D (funext fun i =>
        (congrArg (· * η i) (div_mul_cancel₀ s ht').symm).trans (mul_assoc _ _ _))
    exact (h5 ▸ h4).comp_ofReal
  have h3 : (fun s : ℝ => D fun i => s * η i) =ᶠ[𝓝[>] 0] fun _ => D fun i => (1 : ℝ) * η i := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with a ha
    exact (constant_of_has_deriv_right_zero (fun t ht => (key t (ha.1.trans_le ht.1)
      ht.2).continuousAt.continuousWithinAt) (fun t ht => (key t (ha.1.trans_le ht.1)
        ht.2.le).hasDerivWithinAt) 1 ⟨ha.2, le_rfl⟩).symm
  have h4 := tendsto_nhds_unique (h1.congr' h3) tendsto_const_nhds
  simpa using h4.symm

/-- The annulus potential tends to zero along scalings. -/
theorem eventually_tendsto_bidifferentialPotential {ρ : ℂ → ℂ} (hρ : AnalyticAt ℂ ρ 0)
    (h0 : ρ 0 = 0) (h1 : deriv ρ 0 ≠ 0) : ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ),
      Tendsto (fun s : ℝ => bidifferentialPotential ρ fun i => s * η i) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, -, hc, -⟩ := exists_annulusSeries hρ h0 h1 1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hc
  filter_upwards [hc, Metric.ball_mem_nhds 0 hr] with η h2 h3
  refine squeeze_zero_norm' (a := fun s => (∑' e, ‖c e * ∏ i, η i ^ (e i + 1)‖) * s) ?_
    (((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
  have h4 := hball (y := fun i => (s : ℂ) * η i) (by
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_smul_le (s : ℂ) η) ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg η) hs.2).trans_lt (mem_ball_zero_iff.1 h3))
  refine h4.norm_le_of_bounded (h2.summable.norm.hasSum.mul_right s) fun e => ?_
  have h5 : ∏ i, ((s : ℂ) * η i) ^ (e i + 1) =
      (∏ i, η i ^ (e i + 1)) * (s : ℂ) ^ (e 0 + e 1 + 2) := by
    simp only [Fin.prod_univ_two]
    ring
  rw [h5, ← mul_assoc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hs.1.le hs.2 (by omega)) (norm_nonneg _)

/-- **The annulus potential** is the continuous solution of `(η₁ ∂₁ + η₂ ∂₂) W = Q ∫∫ C` that
vanishes at the origin, and near it the only one. -/
theorem eventuallyEq_annulusPotential_iff {P : ℤ} {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) {W : (Fin 2 → ℂ) → ℂ} (hW : ContinuousAt W 0) :
    W =ᶠ[𝓝 0] annulusPotential ⟨ρ, hρ⟩ ↔ W 0 = 0 ∧
      ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), HasDerivAt (fun s : ℂ => W fun i => s * η i)
        (Q * potential (fun t => form (fun U => -logDeriv (mirrorX P Q q) U) (ρ (t 0)) (ρ (t 1)) *
          (deriv ρ (t 0) * deriv ρ (t 1))) η) 1 := by
  have hA := eventually_hasDerivAt_annulusPotential hρ
  constructor
  · intro h
    refine ⟨h.self_of_nhds.trans ?_, ?_⟩
    · simp [annulusPotential, bidifferentialPotential, potential]
    have h1 (η : Fin 2 → ℂ) : Tendsto (fun s : ℂ => fun i => s * η i) (𝓝 1) (𝓝 η) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hA, h.eventually_nhds] with η h2 h3
    exact h2.congr_of_eventuallyEq ((h1 η).eventually h3)
  · rintro ⟨h0, h⟩
    refine (eventually_eq_zero_of_hasDerivAt_scaling
      (D := fun η => W η - annulusPotential ⟨ρ, hρ⟩ η) ?_ ?_).mono fun η => sub_eq_zero.1
    · filter_upwards [eventually_tendsto_bidifferentialPotential hρ.2.1 hρ.2.2.1 hρ.2.2.2.1]
        with η h1
      have h2 : Tendsto (fun s : ℝ => fun i => (s : ℂ) * η i) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by ext; simp)).mono_left nhdsWithin_le_nhds
      have h3 := (hW.tendsto.comp h2).sub h1
      rwa [h0, sub_zero] at h3
    · filter_upwards [h, hA] with η h1 h2
      have h3 := h1.sub h2
      rwa [sub_self] at h3

end FurtherNotions.AnnulusForm
