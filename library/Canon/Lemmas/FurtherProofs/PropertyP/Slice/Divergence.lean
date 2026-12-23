/-
The divergence of forms of class `L²_1` and the slice.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CoulombPart
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.LocalRegularity

/-!
# The divergence of forms of class `L²_1`

The first component of the deformation operator of a connection `A` is minus the adjoint of the
covariant derivative.  So a form of class `L²_1` lies in the slice through `A` if and only if this
component vanishes.

## Main results

* `FurtherProofs.PropertyP.integral_inner_covForm`: the adjoint.
* `FurtherProofs.PropertyP.isCoclosed_of_divergence_eq_zero`: forms in the slice.
-/

open scoped Manifold ContDiff Quaternion ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

/-- **The first component of the deformation operator is minus the adjoint of the covariant
derivative.** -/
theorem integral_inner_covForm (hA : IsConnection I q A) (J : ↥(frameSobolevJets FormSpace he))
    {φ : M → ℍ[ℝ]} (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪(J.1 x).1, covForm e A φ x⟫ ∂frameVolume e =
      -∫ x, ⟪(∑ k, deformationSymbol k ((J.1 x).2 k) +
        deformationPotential he A x (J.1 x).1) 0, φ x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  set p : Fin 4 → FormSpace →L[ℝ] ℍ[ℝ] := fun k => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k
  have hp : ∀ k (a : FormSpace), a k = p k a := fun k a => rfl
  have h1 := fun k => integral_inner_isWeakFrameDeriv ((J.2 k).clm_comp (p k)) hφ hφc
  have hJ : MemLp (fun x => (J.1 x).1) 2 μ :=
    (ContinuousLinearMap.fst ℝ FormSpace (Fin 4 → FormSpace)).comp_memLp' (Lp.memLp J.1)
  -- the terms of order zero
  set ψ : Fin 4 → M → ℍ[ℝ] := fun k x => ⁅A k x, φ x⁆ - frameDivergence he k x • φ x
  have hψ : ∀ k, MemLp (ψ k) 2 μ := fun k => by
    have hc : Continuous (ψ k) := by
      have := (hA k).1.continuous
      have := hφ.continuous
      have := continuous_frameDivergence he k
      simp only [ψ, Ring.lie_def]
      fun_prop
    refine hc.memLp_of_hasCompactSupport (hφc.mono fun x hx h0 => hx ?_)
    simp [ψ, h0, Ring.lie_def]
  have h2 : ∀ k, Integrable (fun x => ⟪p k (J.1 x).1, ψ k x⟫) μ := fun k =>
    integrable_inner_of_memLp ((p k).comp_memLp' hJ) (hψ k)
  have h3 : ∀ x, ⟪(J.1 x).1, covForm e A φ x⟫ =
      ∑ k, (⟪p k (J.1 x).1, frameDeriv e k φ x + frameDivergence he k x • φ x⟫ +
        ⟪p k (J.1 x).1, ψ k x⟫) := fun x => by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← inner_add_right, covForm_apply]
    congr 1
    simp only [ψ]
    abel
  have h4 : ∀ x, ⟪(∑ k, deformationSymbol k ((J.1 x).2 k) +
      deformationPotential he A x (J.1 x).1) 0, φ x⟫ =
      ∑ k, (⟪p k ((J.1 x).2 k), φ x⟫ - ⟪p k (J.1 x).1, ψ k x⟫) := fun x => by
    rw [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, deformationPotential_apply_zero,
      ← Finset.sum_add_distrib, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deformationSymbol_apply_zero, inner_add_left, inner_add_left, inner_sub_right,
      inner_lie_left ((hA k).2.1 x), real_inner_smul_left, real_inner_smul_right, hp, hp]
    ring
  have h5 := integral_finsetSum Finset.univ fun k _ => (h1 k).2.1.add (h2 k)
  have h6 := integral_finsetSum Finset.univ fun k _ => (h1 k).1.sub (h2 k)
  simp only [Pi.add_apply, Pi.sub_apply] at h5 h6
  simp only [h3, h4]
  rw [h5, h6, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (h1 k).2.1 (h2 k), integral_sub (h1 k).1 (h2 k), (h1 k).2.2]
  ring

/-- **Forms without divergence lie in the slice.** -/
theorem isCoclosed_of_divergence_eq_zero (hA : IsConnection I q A)
    {J : ↥(frameSobolevJets FormSpace he)} (h : ∀ᵐ x ∂frameVolume e,
      (∑ k, deformationSymbol k ((J.1 x).2 k) + deformationPotential he A x (J.1 x).1) 0 = 0) :
    IsCoclosed e q A fun x => (J.1 x).1 := fun φ hφ => by
  rw [integral_inner_covForm hA J hφ.contMDiff hφ.hasCompactSupport, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with x hx
  rw [hx, inner_zero_left, Pi.zero_apply]

end FurtherProofs.PropertyP
