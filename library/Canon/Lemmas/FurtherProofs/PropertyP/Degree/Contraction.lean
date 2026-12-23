/-
The contraction of the curvature with the velocities of translations and rotations.
-/
import Canon.Lemmas.Manifold.FrameDerivSum
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Orbit
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PointChart

/-!
# The curvature and the velocities of the motions

The derivative of a connection which is moved by translations and rotations is, up to a covariant
derivative, the contraction of the curvature with the velocity.  The exterior derivative of this
contraction is the derivative of the curvature.

## Main results

* `FurtherProofs.PropertyP.exists_hasVelocityAt_single`: paths in the direction of a frame.
* `FurtherProofs.PropertyP.IsPlaneMotion.sum_inner_smul_frameDeriv`: the derivative of a moved
  connection.
* `FurtherProofs.PropertyP.IsPlaneMotion.frameDeriv_inner_velocity`: the velocities commute with
  the frame.
* `FurtherProofs.PropertyP.IsPlaneMotion.covExtDeriv_moveForm`: the exterior derivative.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M}

variable [BoundarylessManifold I M]

/-- Smooth paths in the direction of the frame. -/
theorem exists_hasVelocityAt_single (e : Fin 4 → (x : M) → TangentSpace I x) (x : M) (i : Fin 4) :
    ∃ p : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ p ∧ p 0 = x ∧ HasVelocityAt e p (Pi.single i 1) 0 := by
  set b : ℍ[ℝ] := Quaternion.linearIsometryEquivTuple.symm (EuclideanSpace.single i 1)
  obtain ⟨ε, hε, hS⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_contMDiffAt_frameShift (e := e) (x := x))
  -- a bounded parameter
  set φ : ℝ → ℝ := fun s => ε / 2 * Real.sin (s / (ε / 2)) with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _))
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφd : HasDerivAt φ 1 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).div_const (ε / 2)).sin.const_mul (ε / 2)).congr_deriv ?_
    have := (half_pos hε).ne'
    simp
    field_simp
  set p : ℝ → M := fun s => frameShift e x (φ s • b) with hp
  have h0 : p 0 = x := by simp [hp, hφ0]
  have h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ p := fun s => by
    have hb : ‖b‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans (by simp)
    have h2 : |φ s| ≤ ε / 2 := by
      rw [hφ, abs_mul, abs_of_pos (half_pos hε)]
      exact mul_le_of_le_one_right (half_pos hε).le (Real.abs_sin_le_one _)
    have h3 : φ s • b ∈ Metric.ball 0 ε := by
      rw [mem_ball_zero_iff, norm_smul, hb, mul_one, Real.norm_eq_abs]
      linarith
    exact (hS _ h3).comp s (f := fun s => φ s • b) (hφs.smul contDiff_const).contMDiff.contMDiffAt
  refine ⟨p, h1, h0, ?_⟩
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) I p 0 := h1.mdifferentiable (by simp) 0
  refine h3.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  -- the velocity in a chart
  set ψ := extChartAt I x
  have hs : p 0 ∈ ψ.source := h0 ▸ mem_extChartAt_source x
  have hψ : MDifferentiableAt I 𝓘(ℝ, E) ψ (p 0) := mdifferentiableAt_extChartAt
    (h0 ▸ mem_chart_source H x)
  refine (isInvertible_mfderiv_extChartAt hs).injective ?_
  have h4 : HasDerivAt (fun s => ψ (p s)) (frameDeriv e i ψ x) 0 := by
    have h5 : HasDerivAt (fun s : ℝ => φ s • b) b 0 := by
      simpa using hφd.smul_const b
    have h6 : HasFDerivAt (fun ξ => ψ (frameShift e x ξ)) (frameDifferential e ψ x)
        (φ 0 • b) := by
      rw [hφ0, zero_smul]
      exact hasFDerivAt_comp_frameShift (h0 ▸ hψ)
    refine (h6.comp_hasDerivAt (0 : ℝ) h5).congr_deriv ?_
    rw [frameDifferential_apply, LinearIsometryEquiv.apply_symm_apply]
    simp
  have h5 := DFunLike.congr_fun (h4.hasFDerivAt.unique
    (hψ.hasMFDerivAt.comp (0 : ℝ) h3.hasMFDerivAt).hasFDerivAt) (1 : ℝ)
  refine h5.symm.trans ?_
  have h6 : ∑ k, (Pi.single i (1 : ℝ) : Fin 4 → ℝ) k • e k (p 0) = e i (p 0) := by
    simp [Pi.single_apply]
  refine (one_smul ℝ _).trans ((congrArg _ h0.symm).trans ?_)
  refine (congrArg (mfderiv I 𝓘(ℝ, E) ψ (p 0)) ((one_smul ℝ _).trans h6)).symm

variable [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ) (h : IsPlaneMotion G e v ρ μ)
  {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))

namespace IsPlaneMotion

include h

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
theorem contMDiff_inner_velocity (c : ℂ) (i : Fin 4) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => inner ℝ c (v i x) :=
  (innerSL ℝ c).contDiff.comp_contMDiff (h.contMDiff_velocity i)

include hA

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
theorem contMDiff_moveValue (c : ℂ) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (moveValue v A c) :=
  contMDiff_finsetSum fun i _ => (h.contMDiff_inner_velocity c i).smul (hA i)

include he

/-- **Derivatives of forms along the motions**: they are given by the curvature and by the values on
the velocity. -/
theorem sum_inner_smul_frameDeriv (c : ℂ) (i : Fin 4) (x : M) :
    ∑ k, inner ℝ c (v k x) • frameDeriv e k (A i) x =
      moveForm he v A c i x + frameDeriv e i (moveValue v A c) x +
        ⁅A i x, moveValue v A c x⁆ := by
  obtain ⟨p, hp, hp0, hpv⟩ := exists_hasVelocityAt_single e x i
  set F : ℝ × ℝ → M := fun z => μ (z.1 * c) (p z.2) with hF
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ F := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1 * c : ℂ) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
    exact h.contMDiff.comp (h1.contMDiff.prodMk (hp.comp contDiff_snd.contMDiff))
  have hFd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I F := hFs.mdifferentiable (by simp)
  set B := formPullback he F A
  have hB : ContDiff ℝ ∞ B :=
    contDiffOn_univ.1 (contDiffOn_formPullback isOpen_univ hFs.contMDiffOn hA)
  have hz : ∀ s, F (0, s) = p s := fun s => by simp [hF, h.zero]
  have h1 : ∀ r k, he.coeff k (F (r, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r, 0) (0, 1)) =
      (Pi.single i 1 : Fin 4 → ℝ) k := fun r k =>
    (h.hasVelocityAt_comp hpv (r * c)).coeff_mfderiv he (F := F) (φ := fun s => (r, s))
      (hFd _) ((hasDerivAt_const 0 r).prodMk (hasDerivAt_id 0)) k
  have h2 : ∀ s k, he.coeff k (F (0, s)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (0, s) (1, 0)) =
      inner ℝ c (v k (p s)) := fun s k =>
    (h.hasVelocityAt c (p s)).coeff_mfderiv he (F := F) (φ := fun r => (r, s)) (hFd _)
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 s)) k
  have h3 : ∀ r, B (r, 0) (0, 1) = A i (μ (r * c) x) := fun r => by
    simp only [B, formPullback_apply, h1]
    simp [Pi.single_apply, hF, hp0]
  have h4 : ∀ s, B (0, s) (1, 0) = moveValue v A c (p s) := fun s => by
    simp only [B, formPullback_apply, h2, hz]
    rfl
  have h5 : formCurvature B (0, 0) (1, 0) (0, 1) = moveForm he v A c i x := by
    simp only [B, curvature_formPullback (he := he) isOpen_univ hFs.contMDiffOn hA (mem_univ _), h1,
      h2, hz, hp0]
    simp [moveForm, Pi.single_apply]
  clear_value B
  have hBw : ∀ (v : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (γ' : ℝ × ℝ), γ 0 = (0, 0) → HasDerivAt γ γ' 0 →
      HasDerivAt (fun t => B (γ t) v) (fderiv ℝ B (0, 0) γ' v) 0 := fun v γ γ' hγ0 hγ => by
    rw [← hγ0]
    simpa using ((hB.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hγ).clm_apply
      (hasDerivAt_const 0 v)
  have h6 := hBw (0, 1) (fun r => (r, 0)) (1, 0) rfl
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0))
  have h7 := hBw (1, 0) (fun s => (0, s)) (0, 1) rfl
    ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0))
  have h8 := (h.hasVelocityAt c x).hasDerivAt_comp (f := A i) ((hA i).mdifferentiable (by simp) _)
  have h9 := hpv.hasDerivAt_comp (f := moveValue v A c)
    ((h.contMDiff_moveValue hA c).mdifferentiable (by simp) _)
  simp only [h3] at h6
  simp only [h4] at h7
  rw [hp0] at h9
  simp only [Complex.ofReal_zero, zero_mul, h.zero] at h8
  have h11 : frameDeriv e i (moveValue v A c) x = fderiv ℝ B (0, 0) (0, 1) (1, 0) := by
    simpa [Pi.single_apply] using h9.unique h7
  have h12 := h3 0
  rw [Complex.ofReal_zero, zero_mul, h.zero] at h12
  rw [formCurvature, ← h8.unique h6, ← h11, h12, h4, hp0] at h5
  rw [← h5, Ring.lie_def, Ring.lie_def]
  abel

omit hA in
/-- **The velocities of the motions commute with the frame.** -/
theorem frameDeriv_inner_velocity (c : ℂ) (i k : Fin 4) (x : M) :
    frameDeriv e i (fun y => inner ℝ c (v k y)) x =
      ∑ l, inner ℝ c (v l x) * structureFunction he l i k x := by
  have h1 := h.sum_inner_smul_frameDeriv he (A := fun j _ => (Pi.single k 1 : Fin 4 → ℍ[ℝ]) j)
    (fun j => contMDiff_const) c i x
  have h2 : moveValue v (fun j _ => (Pi.single k 1 : Fin 4 → ℍ[ℝ]) j) c =
      fun y => inner ℝ c (v k y) • (1 : ℍ[ℝ]) := by
    funext y
    simp [moveValue, Pi.single_apply]
  have h3 := (h.contMDiff_inner_velocity c k).mdifferentiable (by simp) x
  rw [h2, frameDeriv_fun_smul e i h3 mdifferentiableAt_const] at h1
  have h4 : ∀ j, curvature he (fun j _ => (Pi.single k 1 : Fin 4 → ℍ[ℝ]) j) j i x =
      -(structureFunction he j i k x • (1 : ℍ[ℝ])) := fun j => by
    have h5 : ⁅(Pi.single k 1 : Fin 4 → ℍ[ℝ]) j, (Pi.single k 1 : Fin 4 → ℍ[ℝ]) i⁆ = 0 := by
      simp only [Pi.single_apply]
      split_ifs <;> simp [Ring.lie_def]
    rw [curvature, extDeriv, frameDeriv_fun_const, frameDeriv_fun_const, h5]
    simp [Pi.single_apply]
  simp only [frameDeriv_fun_const, smul_zero, Finset.sum_const_zero, moveForm, h4, Ring.lie_def,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self, add_zero, zero_add] at h1
  refine sub_eq_zero.1 ((smul_eq_zero.1 (Eq.trans ?_ h1.symm)).resolve_right
    (one_ne_zero (α := ℍ[ℝ])))
  rw [sub_eq_neg_add, add_smul, neg_smul, Finset.sum_smul]
  simp only [mul_smul, smul_neg, Finset.sum_neg_distrib]

include hA in
/-- **The exterior derivative of the contraction of the curvature** with the velocity of the
motions. -/
theorem covExtDeriv_moveForm (c : ℂ) (i j : Fin 4) (x : M) :
    covExtDeriv he A (moveForm he v A c) i j x =
      ∑ k, inner ℝ c (v k x) • frameDeriv e k (curvature he A i j) x +
        ⁅moveValue v A c x, curvature he A i j x⁆ := by
  have hF : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (curvature he A i j) x := fun i j =>
    (contMDiff_curvature he hA i j).mdifferentiable (by simp) x
  have h1 : ∀ i j, frameDeriv e i (moveForm he v A c j) x =
      ∑ k, (inner ℝ c (v k x) • frameDeriv e i (curvature he A k j) x +
        (∑ l, inner ℝ c (v l x) * structureFunction he l i k x) •
          curvature he A k j x) := fun i j => by
    refine (frameDeriv_sum (e := e) Finset.univ i (f := fun k y => inner ℝ c (v k y) •
      curvature he A k j y) (fun k _ => (h.contMDiff_inner_velocity c k).smul
        (contMDiff_curvature he hA k j)) x).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [frameDeriv_fun_smul e i ((h.contMDiff_inner_velocity c k).mdifferentiable (by simp) x)
      (hF k j), h.frameDeriv_inner_velocity he]
  have h2 : ∀ i j k, frameDeriv e i (curvature he A j k) x =
      -frameDeriv e i (curvature he A k j) x := fun i j k => by
    have h3 := frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℍ[ℝ]) (hF k j)
    have h4 : curvature he A j k = fun y =>
        (-ContinuousLinearMap.id ℝ ℍ[ℝ]) (curvature he A k j y) :=
      funext fun y => curvature_neg he A k j y
    rw [h4, h3]
    rfl
  have h3 : ∀ i j, ∑ k, (∑ l, inner ℝ c (v l x) * structureFunction he l i k x) •
      curvature he A k j x = ∑ k, inner ℝ c (v k x) •
        ∑ l, structureFunction he k i l x • curvature he A l j x := fun i j => by
    simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have h4 : ∑ k, structureFunction he i j k x • moveForm he v A c k x =
      -∑ k, inner ℝ c (v k x) •
        ∑ l, structureFunction he i j l x • curvature he A l k x := by
    simp only [moveForm, Finset.smul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [curvature_neg he A l k, smul_neg, smul_neg, smul_comm]
  have h5 := Finset.sum_congr rfl fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) =>
    congrArg (inner ℝ c (v k x) • ·) (bianchi he hA k i j x)
  simp only [covExtDeriv, extDeriv, h1, h4, Finset.sum_add_distrib, h3]
  simp only [h2 i j, curvature_neg he A _ j, structureFunction_neg he _ j, Finset.sum_add_distrib,
    smul_add, smul_neg, neg_smul, Finset.sum_neg_distrib] at h5
  simp only [moveForm, moveValue, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, mul_neg, neg_mul, smul_sub, smul_neg, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib] at h5 ⊢
  linear_combination (norm := abel) -h5

end IsPlaneMotion

end FurtherProofs.PropertyP
