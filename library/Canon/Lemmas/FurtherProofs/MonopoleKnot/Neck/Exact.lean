/-
The constant perturbation along a parallel unit field is exact.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Nondegenerate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Vacuum
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation.Basic

/-!
# The perturbation along a parallel field is exact

On pairs of a function and a one-form, as quaternions, multiplication on the right by a parallel
unit field `N` commutes with the signature operator.  So for a harmonic form `h` the function
`⟪h, N⟫` is constant on a connected manifold, and a form `F N` with `∫ F = 0` is orthogonal to
harmonic forms.  For `F = c + s / 2`, with `s` the scalar curvature, it is coclosed too: the form
`-(s / 2) N` is the curvature of the vacuum.  By the Hodge decomposition it is exact.

## Main results

* `FurtherProofs.MonopoleKnot.IsParallelUnit.signature_mul`: multiplication by a parallel field.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.codifferential_eq_zero`: the form is coclosed.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.exists_frameCurl_eq`: it is exact.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {N : M → ℍ[ℝ]}

/-- The part of order zero of the signature operator on all pairs, through the spin connection. -/
theorem zeroOrder_eq_sum_all {x : M} (q : ℍ[ℝ]) :
    zeroOrder he x q = ∑ i, imQ (Pi.single i 1) *
      ((1 / 2 : ℝ) • (spinCoeff he i x * q - q * spinCoeff he i x)) := by
  have h1 : zeroOrder he x (q.re : ℍ[ℝ]) = 0 := by
    have h0 : ∀ i, imCoord i (q.re : ℍ[ℝ]) = 0 := fun i => by
      fin_cases i <;> simp [imCoord_apply]
    simp [zeroOrder, h0]
  have h2 := zeroOrder_eq_sum (he := he) (x := x) (q := q - (q.re : ℍ[ℝ])) (by simp)
  rw [map_sub, h1, sub_zero] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub, sub_mul, Quaternion.coe_commutes, sub_sub_sub_cancel_right]

/-- **Multiplication by a parallel field** commutes with the signature operator. -/
theorem IsParallelUnit.signature_mul (hN : IsParallelUnit he N) {q : M → ℍ[ℝ]} {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x) :
    signature he (fun y => q y * N y) x = signature he q x * N x := by
  simp only [signature, signatureAt_apply, zeroOrder_eq_sum_all, unitMul_apply, unit,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frameDeriv_fun_mul e i hq (hN.contMDiff.mdifferentiableAt (by simp)), hN.frameDeriv_eq]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
  abel

/-- The codifferential of a linear combination of one-forms. -/
theorem codifferential_comb {μ ν : Fin 3 → M → ℝ} {x : M}
    (hμ : ∀ l, MDifferentiableAt I 𝓘(ℝ) (μ l) x) (hν : ∀ l, MDifferentiableAt I 𝓘(ℝ) (ν l) x)
    (s t : ℝ) : codifferential he (fun l y => s * μ l y + t * ν l y) x =
      s * codifferential he μ x + t * codifferential he ν x := by
  have hd : ∀ i, frameDeriv e i (fun y => s * μ i y + t * ν i y) x =
      s * frameDeriv e i (μ i) x + t * frameDeriv e i (ν i) x := fun i =>
    frameDeriv_comb (e := e) (hμ i) (hν i) s t i
  simp only [codifferential, hd, Fin.sum_univ_three]
  ring

end General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {N : Y → ℍ[ℝ]}

/-- **The form is coclosed**: the constant and the scalar curvature along a parallel field. -/
theorem IsParallelUnit.codifferential_eq_zero (hN : IsParallelUnit he N) (c : ℝ) (x : Y) :
    codifferential he (fun k y => (c + 2 * quarterScalar he y) * imCoord k (N y)) x = 0 := by
  have hNk : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => imCoord k (N y) := fun k =>
    (imCoord k).contMDiff.comp hN.contMDiff
  -- the field is coclosed
  have h1 : codifferential he (fun k y => imCoord k (N y)) x = 0 := by
    have h := hN.signature_mul (q := fun _ => (1 : ℍ[ℝ])) (x := x) mdifferentiableAt_const
    have h0 : signature he (fun _ : Y => (1 : ℍ[ℝ])) x = 0 := by
      have h0 : ∀ i, imCoord i (1 : ℍ[ℝ]) = 0 := fun i => by fin_cases i <;> simp [imCoord_apply]
      simp [signature, signatureAt_apply, frameDeriv_constant, zeroOrder, h0]
    simp only [one_mul, h0, zero_mul] at h
    rw [← reCoord_signature he (hN.contMDiff.mdifferentiableAt (by simp)), h, map_zero]
  -- the curvature of the vacuum is closed
  set u : (x : Y) → TangentSpace (𝓡 3) x := fun y => ∑ j, imCoord j (N y) • e j y
  have hu : direction he u = fun y j => imCoord j (N y) := funext fun y =>
    direction_sum_smul he (n := fun y j => imCoord j (N y)) (sum_imCoord_sq (hN.mul_self y))
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) :=
    hu ▸ contMDiff_pi_space.2 hNk
  have hu' : ∀ y, imQ (direction he u y) = N y := fun y => by
    have h := (re_eq_zero_and_norm_eq_one (hN.mul_self y)).1
    ext <;> simp [hu, imQ_re, imQ_imI, imQ_imJ, imQ_imK, imCoord_apply, h]
  have ha := hN.contMDiff_vacuumForm
  have h2 : codifferential he (fun k y => starCurvature he u (vacuumForm he N) y k) x = 0 := by
    have h3 : codifferential he (fun k => areaComponent e (direction he u) (k + 1) (k + 2)) x = 0 :=
      neg_eq_zero.2 (sum_frameDeriv_areaComponent he hdir (Filter.Eventually.of_forall fun y => by
        simpa [hu, dotProduct, sq] using sum_imCoord_sq (hN.mul_self y)))
    have h4 := codifferential_comb (he := he)
      (fun k => (contMDiff_pi_space.1 (contMDiff_frameCurl_pi he ha) k).mdifferentiableAt (by simp))
      (fun k => (contMDiff_areaComponent he hdir (k + 1) (k + 2)).mdifferentiableAt (by simp))
      (x := x) 1 (-1)
    rw [codifferential_frameCurl he ha x, h3, mul_zero, mul_zero, add_zero] at h4
    simpa only [starCurvature_eq_frameCurl_sub, sub_eq_add_neg, neg_one_mul, one_mul] using h4
  simp only [hN.starCurvature_vacuumForm hdir hu'] at h2
  have h5 := codifferential_comb (he := he) (x := x)
    (ν := fun k y => -2 * quarterScalar he y * imCoord k (N y))
    (fun k => (hNk k).mdifferentiableAt (by simp))
    (fun k => ((contMDiff_const.mul (contMDiff_quarterScalar he)).mul
      (hNk k)).mdifferentiableAt (by simp)) c (-1)
  rw [h1, h2, mul_zero, mul_zero, add_zero] at h5
  rw [← h5]
  congr 1
  funext k y
  ring

/-- **The perturbation along a parallel field is exact** when its mean is zero. -/
theorem IsParallelUnit.exists_frameCurl_eq [ConnectedSpace Y] (hN : IsParallelUnit he N) {c : ℝ}
    (hc : ∫ y, (c + 2 * quarterScalar he y) ∂frameVolume e = 0) :
    ∃ ξ : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ ∧ ∀ y k,
      frameCurl he (fun i z => ξ z i) k y = (c + 2 * quarterScalar he y) * imCoord k (N y) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set F : Y → ℝ := fun y => c + 2 * quarterScalar he y
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F :=
    contMDiff_const.add (contMDiff_const.mul (contMDiff_quarterScalar he))
  obtain ⟨p, q, hp, hq, hSq, hpq⟩ :=
    exists_signature_decomposition_smooth he (y := fun y => F y • N y) (hF.smul hN.contMDiff)
  -- the harmonic part vanishes
  have hq0 : ∀ y, q y = 0 := by
    have hqN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => q y * N y :=
      contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq hN.contMDiff
    have h1 := (frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hqN fun y => by
      rw [hN.signature_mul (hq.mdifferentiableAt h0), hSq, zero_mul]).1
    obtain ⟨y₀⟩ : Nonempty Y := inferInstance
    have h2 : ∀ y, ⟪N y, q y⟫ = -reCoord (q y₀ * N y₀) := fun y => by
      have h3 : reCoord (q y * N y) = reCoord (q y₀ * N y₀) :=
        eq_of_frameDeriv_eq_zero he ((reCoord.contMDiff.comp hqN).mdifferentiable h0) h1 y y₀
      rw [← h3, reCoord_apply, Quaternion.inner_def]
      simp [(re_eq_zero_and_norm_eq_one (hN.mul_self y)).1]
      ring
    refine eq_zero_of_integral_inner_self he hq.continuous ?_
    have h3 := integral_inner_signature he hp hq
    simp only [hSq, inner_zero_right, integral_zero] at h3
    have h4 : ∀ y, ⟪q y, q y⟫ =
        F y * -reCoord (q y₀ * N y₀) - ⟪signature he p y, q y⟫ := fun y => by
      rw [← h2, ← real_inner_smul_left, ← hpq, inner_add_left]
      ring
    simp only [h4]
    have := isLocallyFiniteMeasure_frameVolume he
    have h5 : Integrable (fun y => F y * -reCoord (q y₀ * N y₀)) (frameVolume e) :=
      (hF.continuous.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub h5 (integrable_inner_of_continuous he
      (contMDiff_signature he hp).continuous hq.continuous), ← h3, integral_mul_const, hc, zero_mul,
      sub_zero]
  simp only [hq0, add_zero] at hpq
  -- the exact part vanishes
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => reCoord (p y) := reCoord.contMDiff.comp hp
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => imCoords (p y) :=
    imCoords.contMDiff.comp hp
  have h1 : ∀ y k, frameDeriv e k (fun y => reCoord (p y)) y =
      1 * (F y * imCoord k (N y)) + -1 * frameCurl he (fun i z => imCoords (p z) i) k y :=
    fun y k => by
      have h := congrArg (imCoord k) (hpq y)
      rw [imCoord_signature he (hp.mdifferentiableAt h0), map_smul, smul_eq_mul] at h
      simp only [imCoords_apply, ← h]
      ring
  have h2 : (fun y k => frameDeriv e k (fun y => reCoord (p y)) y) ∈ harmonicForms he := by
    refine (mem_harmonicForms he).2 ⟨contMDiff_frameDeriv_pi he hf,
      fun k y => frameCurl_frameDeriv he hf k y, fun y => ?_⟩
    have h3 := codifferential_comb (he := he) (x := y) (μ := fun k y => F y * imCoord k (N y))
      (fun k => (hF.mul ((imCoord k).contMDiff.comp hN.contMDiff)).mdifferentiableAt h0)
      (fun k => (contMDiff_pi_space.1 (contMDiff_frameCurl_pi he hξ) k).mdifferentiableAt h0) 1 (-1)
    rw [hN.codifferential_eq_zero, codifferential_frameCurl he hξ, mul_zero, mul_zero,
      add_zero] at h3
    simpa only [h1] using h3
  have h3 := eq_zero_of_mem_harmonicForms he h2 hf fun _ _ => rfl
  refine ⟨_, hξ, fun y k => ?_⟩
  have h4 := (h1 y k).symm.trans (congrFun (congrFun h3 y) k)
  simp only [Pi.zero_apply] at h4
  linarith

end FurtherProofs.MonopoleKnot

end
