/-
The critical points of monopole Floer theory on a closed three-manifold with a parallel unit
field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Vacuum
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.CriticalPoints.Basic

/-!
# Critical points along a parallel field

On a closed three-manifold with a parallel unit field `N` the Chern-Simons-Dirac functional is
perturbed by the one-form `(c + s / 2) N`, with the scalar curvature `s` and a constant `c > 0`.
If the flux of the first Chern class along `N` is larger than minus half the integral of `s`, there
are no critical points.  If it is equal, any two critical points are gauge equivalent, and for the
spin-c structure of `N` there is one.

## Main definitions and results

* `FurtherProofs.MonopoleKnot.productPerturbation`: the perturbation.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.eq_of_gradient_eq_zero`: the zeros of the gradient.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.isMonopole_vacuum`: the vacuum is a monopole.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.exists_gaugeField_eq`: it is the only one.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The constant perturbation by the one-form `(c + s / 2) N`, with the scalar curvature `s`. -/
def productPerturbation (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (N : Y → ℍ[ℝ]) (c : ℝ) : MonopoleFloer.Field Y → MonopoleFloer.Field Y := fun _ =>
  (fun x k => (c + 2 * quarterScalar he x) * imCoord k (N x), 0)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {N : Y → ℍ[ℝ]} {c : ℝ} {x : MonopoleFloer.Field Y}

/-- The zeros of the gradient are the solutions of the Dirac equation and the curvature
equation. -/
theorem gradient_productPerturbation_eq_zero_iff :
    gradient he u (productPerturbation he N c) x = 0 ↔ (∀ y, diracOperator he u x.1 x.2 y = 0) ∧
      ∀ y k, starCurvature he u x.1 y k +
        cliffordCLM k (x.2 y) (x.2 y * imQ (direction he u y)) +
          (c + 2 * quarterScalar he y) * imCoord k (N y) = 0 := by
  rw [and_comm]
  refine Prod.ext_iff.trans (and_congr ?_ ?_)
  · simp only [funext_iff, gradient, productPerturbation, im_quadratic_eq_cliffordCLM,
      Prod.fst_zero, Pi.zero_apply]
    refine forall_congr' fun y => forall_congr' fun k => ?_
    rw [show ∀ p q r : ℝ, p - 2 * (-(1 / 2) * q) + r = p + q + r from fun p q r => by ring]
  · simp only [funext_iff, gradient, productPerturbation, Prod.snd_zero, Pi.zero_apply, add_zero]

/-- The constant connection and spinor of the vacuum solve the equations. -/
theorem IsParallelUnit.gradient_vacuum (hN : IsParallelUnit he N)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu : ∀ y, imQ (direction he u y) = N y) (hc : 0 ≤ c) :
    gradient he u (productPerturbation he N c)
      (vacuumForm he N, fun _ => ((√c : ℝ) : ℍ[ℝ])) = 0 := by
  refine gradient_productPerturbation_eq_zero_iff.2 ⟨fun y => ?_, fun y k => ?_⟩
  · simp only [diracOperator_eq, hN.nabla_vacuumForm hu, mul_zero, Finset.sum_const_zero, neg_zero]
  · have h1 : cliffordCLM k ((√c : ℝ) : ℍ[ℝ]) (((√c : ℝ) : ℍ[ℝ]) * N y) =
        -(c * imCoord k (N y)) := by
      rw [← (Quaternion.coe_commutes (√c) (N y)).symm, cliffordCLM_apply, ← mul_assoc,
        inner_mul_self_left, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc,
        mul_comm c, ← neg_mul, imCoord_apply]
      congr 1
      fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp only [hN.starCurvature_vacuumForm hdir hu, hu, h1]
    ring

/-- **The vacuum is a monopole.** -/
theorem IsParallelUnit.isMonopole_vacuum [Nonempty Y] (hN : IsParallelUnit he N)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu : ∀ y, imQ (direction he u y) = N y) (hc : 0 < c) :
    IsMonopole he u (productPerturbation he N c)
      (vacuumForm he N, fun _ => ((√c : ℝ) : ℍ[ℝ])) where
  smooth := ⟨hN.contMDiff_vacuumForm, contMDiff_const⟩
  spinor_ne_zero h := (Real.sqrt_pos.2 hc).ne'
    (congrArg QuaternionAlgebra.re (congrFun h (Classical.arbitrary Y)))
  gradient_eq_zero := hN.gradient_vacuum hdir hu hc.le

/-- Two spinors of norm `√c` that are eigenvectors of one unit vector for the complex structure of
another one differ by a complex number of modulus one. -/
theorem exists_spinorSMul_eq {n : Fin 3 → ℝ} {q ψ φ : ℍ[ℝ]} (hn : imQ n * imQ n = -1)
    (hc : 0 < c) (hψ : ‖ψ‖ ^ 2 = c) (hφ : ‖φ‖ ^ 2 = c) (h1 : ψ * imQ n = q * ψ)
    (h2 : φ * imQ n = q * φ) :
    ‖(⟨c⁻¹ * ⟪ψ, φ⟫, -(c⁻¹ * ⟪ψ * imQ n, φ⟫)⟩ : ℂ)‖ = 1 ∧
      spinorSMul n ⟨c⁻¹ * ⟪ψ, φ⟫, -(c⁻¹ * ⟪ψ * imQ n, φ⟫)⟩ ψ = φ := by
  have hψ0 : ψ ≠ 0 := fun h => hc.ne' (by simpa [h] using hψ.symm)
  set G : ℍ[ℝ] := c⁻¹ • (star ψ * φ) with hG
  have hψG : ψ * G = φ := by
    rw [hG, mul_smul_comm, ← mul_assoc, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, ← sq, hψ, Quaternion.coe_mul_eq_smul, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  have hGn : G * imQ n = imQ n * G := mul_left_cancel₀ hψ0 (by
    rw [← mul_assoc, hψG, h2, ← mul_assoc, h1, mul_assoc, hψG])
  set p : ℍ[ℝ] := G - (G.re : ℍ[ℝ]) with hp
  have hp0 : p.re = 0 := by simp [hp]
  have hpn : p * imQ n = imQ n * p := by
    rw [hp, sub_mul, mul_sub, hGn, Quaternion.coe_commutes]
  have h3 := eq_inner_smul_of_commute hn hp0 hpn
  have h4 : ⟪imQ n, p⟫ = c⁻¹ * ⟪ψ * imQ n, φ⟫ := by
    have e1 : ⟪imQ n, (G.re : ℍ[ℝ])⟫ = 0 := by simp [Quaternion.inner_def, imQ_re]
    rw [hp, inner_sub_right, e1, sub_zero, hG, inner_smul_right]
    congr 1
    simp only [Quaternion.inner_def]
    simp
    ring
  have h5 : G.re = c⁻¹ * ⟪ψ, φ⟫ := by
    simp only [hG, Quaternion.inner_def]
    simp
  have h6 : ψ * (((c⁻¹ * ⟪ψ, φ⟫ : ℝ) : ℍ[ℝ]) - (-(c⁻¹ * ⟪ψ * imQ n, φ⟫)) • imQ n) = φ := by
    rw [neg_smul, sub_neg_eq_add, ← h4, ← h3, ← h5, hp, add_sub_cancel, hψG]
  refine ⟨?_, h6⟩
  have h7 : ∀ r s : ℝ, ‖(r : ℍ[ℝ]) - s • imQ n‖ ^ 2 = r ^ 2 + s ^ 2 := fun r s => by
    have e1 : ⟪(r : ℍ[ℝ]), imQ n⟫ = 0 := by simp [Quaternion.inner_def, imQ_re]
    rw [norm_sub_sq_real, inner_smul_right, e1, norm_smul, (re_eq_zero_and_norm_eq_one hn).2,
      Quaternion.norm_coe, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h8 := congrArg (fun w => ‖w‖ ^ 2) h6
  simp only [norm_mul, mul_pow, h7, hψ, hφ] at h8
  have h9 := mul_left_cancel₀ hc.ne' (h8.trans (mul_one c).symm)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, one_pow, ← h9]
  ring

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- **The zeros of the gradient in top degree.** -/
theorem IsParallelUnit.eq_of_gradient_eq_zero (hN : IsParallelUnit he N) (hu : ∀ y, u y ≠ 0)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hc : 0 ≤ c)
    (hx : IsSmoothField x) (h : gradient he u (productPerturbation he N c) x = 0)
    (hflux : 0 ≤ chernFlux he u N + 2 * ∫ y, quarterScalar he y ∂frameVolume e) :
    (∀ y, ‖x.2 y‖ ^ 2 = c ∧ x.2 y * imQ (direction he u y) = N y * x.2 y ∧
        ∀ i, nabla he u x.1 x.2 i y = 0) ∧
      chernFlux he u N + 2 * ∫ y, quarterScalar he y ∂frameVolume e = 0 := by
  obtain ⟨hD, hF⟩ := gradient_productPerturbation_eq_zero_iff.1 h
  have h1 : ∫ y, (∑ k, starCurvature he u x.1 y k * imCoord k (N y) + 2 * quarterScalar he y)
      ∂frameVolume e = chernFlux he u N + 2 * ∫ y, quarterScalar he y ∂frameVolume e := by
    have h3 : Continuous fun y => ∑ k, starCurvature he u x.1 y k * imCoord k (N y) :=
      continuous_finsetSum _ fun k _ => (continuous_starCurvature hdir hx.1 k).mul
        ((imCoord k).continuous.comp hN.contMDiff.continuous)
    rw [integral_add (integrable_frameVolume he h3) (integrable_frameVolume he
      ((contMDiff_quarterScalar he).continuous.const_mul 2)),
      hN.integral_starCurvature hdir hx.1, integral_const_mul]
  rw [← h1] at hflux ⊢
  exact hN.eq_of_solution hdir (fun y => direction_sq_add_sq_add_sq he u (hu y)) hx.1 hx.2 hc hD hF
    hflux

/-- **In top degree any two zeros of the gradient are gauge equivalent.** -/
theorem IsParallelUnit.exists_gaugeField_eq (hN : IsParallelUnit he N) (hu : ∀ y, u y ≠ 0)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hc : 0 < c)
    (hflux : 0 ≤ chernFlux he u N + 2 * ∫ y, quarterScalar he y ∂frameVolume e)
    {x' : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (h : gradient he u (productPerturbation he N c) x = 0)
    (h' : gradient he u (productPerturbation he N c) x' = 0) :
    ∃ g ∈ gaugeGroup Y, x' = gaugeField he u g x := by
  have hns : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hdir
  have hn1 : ∀ y, imQ (direction he u y) * imQ (direction he u y) = -1 := fun y =>
    (direction_relations hdir (fun y => direction_sq_add_sq_add_sq he u (hu y)) y).1
  obtain ⟨h1, -⟩ := hN.eq_of_gradient_eq_zero hu hdir hc.le hx h hflux
  obtain ⟨h2, -⟩ := hN.eq_of_gradient_eq_zero hu hdir hc.le hx' h' hflux
  set g : Y → ℂ := fun y => ⟨c⁻¹ * ⟪x.2 y, x'.2 y⟫,
    -(c⁻¹ * ⟪x.2 y * imQ (direction he u y), x'.2 y⟫)⟩ with hgdef
  have key := fun y => exists_spinorSMul_eq (hn1 y) hc (h1 y).1 (h2 y).1 (h1 y).2.1 (h2 y).2.1
  have hg : g ∈ gaugeGroup Y := by
    refine ⟨?_, fun y => (key y).1⟩
    have e1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => c⁻¹ * ⟪x.2 y, x'.2 y⟫ :=
      contMDiff_const.mul (contMDiff_bilin (innerSL ℝ) hx.2 hx'.2)
    have e2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
        fun y => -(c⁻¹ * ⟪x.2 y * imQ (direction he u y), x'.2 y⟫) :=
      (contMDiff_const.mul (contMDiff_bilin (innerSL ℝ)
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx.2 hns) hx'.2)).neg
    exact (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contMDiff.comp (e1.prodMk_space e2)
  refine ⟨g, hg, ?_⟩
  have h3 : (gaugeField he u g x).2 = x'.2 := funext fun y => (key y).2
  refine Prod.ext (funext fun y => funext fun i => ?_) h3.symm
  have h4 := nabla_gaugeField hu hdir hg hx i y
  rw [(h1 y).2.2 i, h3] at h4
  have h5 := (h2 y).2.2 i
  simp only [nabla, spinorDeriv, spinorSMul, zero_mul] at h4 h5
  have h6 : (((gaugeField he u g x).1 y i - x'.1 y i) / 2) •
      (x'.2 y * imQ (direction he u y)) = 0 := by
    linear_combination (norm := module) h5 - h4
  rcases smul_eq_zero.1 h6 with h7 | h7
  · linarith
  · exfalso
    have h8 := congrArg (fun w => ‖w‖ ^ 2) h7
    simp only [norm_mul, mul_pow, (h2 y).1, (re_eq_zero_and_norm_eq_one (hn1 y)).2, norm_zero] at h8
    simp at h8
    exact hc.ne' h8

end FurtherProofs.MonopoleKnot

end
