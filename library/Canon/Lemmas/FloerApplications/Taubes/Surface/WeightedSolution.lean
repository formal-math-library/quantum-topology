/-
Solutions with weights of a massive Cauchy-Riemann equation on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.BoundedSolution

/-!
# Solutions with weights on a punctured surface

The equation `df(X) + i df(iX) + r f̄ = g` with a large mass `r` has exactly one solution `f` with
`exp (H) f` bounded, for every right side with that property, if the derivative of `H` is bounded.

## Main results

* `FarFloer.Taubes.surfaceOperator_exp_neg_smul`: the operator and an exponential factor.
* `FarFloer.Taubes.exists_forall_existsUnique_weighted`: solutions with weights.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ} {H : v.Domain → ℝ}
  {z : v.Domain}

/-- The operator of an exponential. -/
theorem surfaceOperator_exp_neg (hz : z ∈ v.interior)
    (hH : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) H z) :
    surfaceOperator v X 0 (fun z => (Real.exp (-H z) : ℂ)) z =
      -(Real.exp (-H z) * surfaceOperator v X 0 (fun z => (H z : ℂ)) z) := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) H z L := ⟨_, hH.hasMFDerivAt⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (H z : ℂ)) z (ofRealCLM.comp L) :=
    ofRealCLM.hasMFDerivAt.comp z hL
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (Real.exp (-H z) : ℂ)) z
      (ofRealCLM.comp (-Real.exp (-H z) • L)) := by
    have h3 : HasFDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-H z) • .id ℝ ℝ) (H z) :=
      (hasDerivAt_neg (H z)).exp.hasFDerivAt.congr_fderiv (by ext; simp)
    exact ofRealCLM.hasMFDerivAt.comp z (h3.hasMFDerivAt.comp z hL)
  rw [surfaceOperator_eq hz h1, surfaceOperator_eq hz h2]
  change ((-Real.exp (-H z) * L (X z) : ℝ) : ℂ) + I * ((-Real.exp (-H z) * L (I * X z) : ℝ) : ℂ) +
    0 = -(_ * ((L (X z) : ℂ) + I * (L (I * X z) : ℂ) + 0))
  push_cast
  ring

/-- The operator of a function with an exponential factor. -/
theorem surfaceOperator_exp_neg_smul [T1Space v.Domain]
    (hH : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H v.interior)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
    surfaceOperator v X T (fun z => Real.exp (-H z) • f z) = fun z => Real.exp (-H z) •
      surfaceOperator v X (fun z =>
        -ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z) + T z) f z := by
  funext z
  by_cases hz : z ∈ v.interior
  · have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (Real.exp (-H z) : ℂ)) v.interior :=
      ofRealCLM.contMDiff.comp_contMDiffOn (Real.contDiff_exp.contMDiff.comp_contMDiffOn hH.neg)
    have h2 := surfaceOperator_mul (T := T) (X := X)
      (fun z => mdifferentiableAt_of_contMDiffOn hf)
      (fun z => mdifferentiableAt_of_contMDiffOn h1) z
    have h3 := surfaceOperator_sub_surfaceOperator (X := X) (f := f) hz (fun z =>
      -ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z) + T z) T
    have h4 : (-ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z) + T z)
        (f z) = -(surfaceOperator v X 0 (fun z => (H z : ℂ)) z * f z) + T z (f z) := rfl
    rw [surfaceOperator_exp_neg hz (mdifferentiableAt_of_contMDiffOn hH hz)] at h2
    simp only [real_smul]
    rw [h4] at h3
    linear_combination h2 - Real.exp (-H z) * h3
  · rw [surfaceOperator_of_mem_punctures (not_not.1 hz),
      surfaceOperator_of_mem_punctures (not_not.1 hz), smul_zero]

/-- **Solutions with weights** exist and are unique if the mass `r` is large. -/
theorem exists_forall_existsUnique_weighted [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) (K : ℝ) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, ∀ H : v.Domain → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H v.interior →
      (∀ z ∈ v.interior, ‖surfaceOperator v X 0 (fun z => (H z : ℂ)) z‖ ≤ K) →
      ∀ g : v.Domain → ℂ, (∀ p ∈ v.punctures, g p = 0) →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior → (∃ C, ∀ z, ‖Real.exp (H z) • g z‖ ≤ C) →
        ∃! f : v.Domain → ℂ, ((∀ p ∈ v.punctures, f p = 0) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ ∃ C, ∀ z, ‖Real.exp (H z) • f z‖ ≤ C) ∧
          surfaceOperator v X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) f = g := by
  obtain ⟨r₀, hr₀⟩ := exists_forall_existsUnique_bounded hX K
  refine ⟨r₀, fun r hr H hH hHK g hg0 hg hgC => ?_⟩
  have he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => Real.exp (H z)) v.interior :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn hH
  have he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => Real.exp (-H z)) v.interior :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn hH.neg
  have hee (z : v.Domain) (w : ℂ) : Real.exp (-H z) • Real.exp (H z) • w = w := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hee' (z : v.Domain) (w : ℂ) : Real.exp (H z) • Real.exp (-H z) • w = w := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hB : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun z =>
      -ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z)) v.interior :=
    ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn (contMDiffOn_surfaceOperator
      (fun z hz => exists_isCoordinate hX hz) contMDiffOn_const
        (ofRealCLM.contMDiff.comp_contMDiffOn hH))).neg
  obtain ⟨h, ⟨⟨h0, hs, C, hC⟩, h1⟩, h2⟩ := hr₀ r hr _ hB (fun z hz => by
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans (hHK z hz))
    (fun z => Real.exp (H z) • g z) (fun p hp => by rw [hg0 p hp, smul_zero]) (he.smul hg) hgC
  refine ⟨fun z => Real.exp (-H z) • h z, ⟨⟨fun p hp => by simp only [h0 p hp, smul_zero],
    he'.smul hs, C, fun z => (congrArg norm (hee' z (h z))).trans_le (hC z)⟩, ?_⟩,
    fun f ⟨⟨hf0, hf, D, hD⟩, hfg⟩ => ?_⟩
  · rw [surfaceOperator_exp_neg_smul hH hs, h1]
    exact funext fun z => hee z (g z)
  · have h3 := h2 (fun z => Real.exp (H z) • f z) ⟨⟨fun p hp => by
      simp only [hf0 p hp, smul_zero], he.smul hf, D, hD⟩, ?_⟩
    · exact funext fun z => by rw [← h3, hee]
    · have h4 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => Real.exp (H z) • f z) v.interior :=
        he.smul hf
      have h5 := surfaceOperator_exp_neg_smul (X := X) (T := fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) hH
        h4
      simp only [hee] at h5
      rw [hfg] at h5
      exact funext fun z => by rw [h5, hee']

end FarFloer.Taubes
