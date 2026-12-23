/-
Gauge transformations and variations of the curvature on framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# Gauge transformations and variations of the curvature

## Main results

* `FurtherProofs.PropertyP.gaugeTransform_mul`: gauge transformations act from the right.
* `FurtherProofs.PropertyP.curvature_gaugeTransform`: the curvature of the transform by `u` is
  `u⁻¹ F u`.
* `FurtherProofs.PropertyP.curvature_add`: the curvature of `A + a` is
  `F_A + d_A a + a ∧ a`.
* `FurtherProofs.PropertyP.selfDualCurvature_add`: its self-dual part.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {x : M}

/-- The derivative of the inverse of a function with values in the quaternions. -/
theorem frameDeriv_inv {u : M → ℍ[ℝ]} (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x) (h0 : u x ≠ 0)
    (i : ι) :
    frameDeriv e i (fun y => (u y)⁻¹) x = -((u x)⁻¹ * frameDeriv e i u x * (u x)⁻¹) := by
  have h := (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv' (𝕜 := ℝ) h0)).comp x hu.hasMFDerivAt
  unfold frameDeriv
  rw [show (fun y => (u y)⁻¹) = Inv.inv ∘ u from rfl, h.mfderiv]
  exact neg_inj.2 (ContinuousLinearMap.mulLeftRight_apply ℝ ℍ[ℝ] _ _ _)

/-- The transform by one. -/
theorem gaugeTransform_one (A : ι → M → ℍ[ℝ]) : gaugeTransform e 1 A = A := by
  funext i x
  have h : frameDeriv e i (1 : M → ℍ[ℝ]) x = 0 := frameDeriv_fun_const e i (1 : ℍ[ℝ]) x
  simp [gaugeTransform, h]

/-- **Gauge transformations act from the right.** -/
theorem gaugeTransform_mul {u v : M → ℍ[ℝ]} (hu : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) u)
    (hv : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) v) (hu0 : ∀ x, u x ≠ 0) (A : ι → M → ℍ[ℝ]) :
    gaugeTransform e (u * v) A = gaugeTransform e v (gaugeTransform e u A) := by
  funext i x
  have h : frameDeriv e i (u * v) x = u x * frameDeriv e i v x + frameDeriv e i u x * v x :=
    frameDeriv_fun_mul e i (hu x) (hv x)
  have h1 : (u x)⁻¹ * (u x * frameDeriv e i v x) = frameDeriv e i v x := by
    rw [← mul_assoc, inv_mul_cancel₀ (hu0 x), one_mul]
  simp only [gaugeTransform, Pi.mul_apply, h, mul_inv_rev, mul_add, add_mul]
  rw [mul_assoc (v x)⁻¹ (u x)⁻¹ (u x * _), h1]
  noncomm_ring

end Gauge

section Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The curvature of a sum.** -/
theorem curvature_add {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {A a : ι → M → ℍ[ℝ]} {x : M}
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) (i j : ι) :
    curvature he (A + a) i j x =
      curvature he A i j x + covExtDeriv he A a i j x + ⁅a i x, a j x⁆ := by
  have h : ∀ k l, frameDeriv e k (A l + a l) x = frameDeriv e k (A l) x + frameDeriv e k (a l) x :=
    fun k l => frameDeriv_fun_add e k (hA l) (ha l)
  simp only [curvature, covExtDeriv, extDeriv, Pi.add_apply, h, smul_add, Finset.sum_add_distrib,
    Ring.lie_def]
  noncomm_ring

/-- **The self-dual curvature of a sum.** -/
theorem selfDualCurvature_add {e : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {A a : Fin 4 → M → ℍ[ℝ]} {x : M}
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) (i : Fin 3) :
    selfDualCurvature he (A + a) i x = selfDualCurvature he A i x + deformation he A a i.succ x +
      selfDual (fun j k => ⁅a j x, a k x⁆) i := by
  simp only [selfDualCurvature, selfDual, deformation, Fin.cons_succ, curvature_add he hA ha]
  abel

end Variation

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The curvature of a gauge transform.** -/
theorem curvature_gaugeTransform (he : IsLocalFrameOn I E ∞ e univ) {u : M → ℍ[ℝ]}
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu0 : ∀ x, u x ≠ 0) {A : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i j : ι) (x : M) :
    curvature he (gaugeTransform e u A) i j x = (u x)⁻¹ * curvature he A i j x * u x := by
  have hd : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e k u) := fun k =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hu
  have hud : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u y := fun y => (hu y).mdifferentiableAt (by simp)
  have hAd : ∀ k y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) y := fun k y =>
    (hA k y).mdifferentiableAt (by simp)
  have hdd : ∀ k y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameDeriv e k u) y := fun k y =>
    (hd k y).mdifferentiableAt (by simp)
  have hinv : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => (u z)⁻¹) y := fun y =>
    ((hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv' (𝕜 := ℝ) (hu0 y))).comp y
      (hud y).hasMFDerivAt).mdifferentiableAt
  have key : ∀ k l, frameDeriv e k (gaugeTransform e u A l) x =
      -((u x)⁻¹ * frameDeriv e k u x * (u x)⁻¹) * A l x * u x +
        (u x)⁻¹ * frameDeriv e k (A l) x * u x + (u x)⁻¹ * A l x * frameDeriv e k u x -
        (u x)⁻¹ * frameDeriv e k u x * (u x)⁻¹ * frameDeriv e l u x +
        (u x)⁻¹ * frameDeriv e k (frameDeriv e l u) x := fun k l => by
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u y)⁻¹ * A l y) x :=
      ((hinv x).hasMFDerivAt.mul' (hAd l x).hasMFDerivAt).mdifferentiableAt
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u y)⁻¹ * A l y * u y) x :=
      (h1.hasMFDerivAt.mul' (hud x).hasMFDerivAt).mdifferentiableAt
    have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u y)⁻¹ * frameDeriv e l u y) x :=
      ((hinv x).hasMFDerivAt.mul' (hdd l x).hasMFDerivAt).mdifferentiableAt
    have h4 := frameDeriv_fun_add e k h2 h3
    rw [frameDeriv_fun_mul e k h1 (hud x), frameDeriv_fun_mul e k (hinv x) (hAd l x),
      frameDeriv_fun_mul e k (hinv x) (hdd l x), frameDeriv_inv (hud x) (hu0 x)] at h4
    refine h4.trans ?_
    noncomm_ring
  have hc := frameDeriv_frameDeriv_sub he i j hu x
  have hc' : frameDeriv e i (frameDeriv e j u) x = frameDeriv e j (frameDeriv e i u) x +
      ∑ k, structureFunction he i j k x • frameDeriv e k u x := by
    rw [← hc]
    abel
  have hG : ∀ X : ℍ[ℝ], u x * ((u x)⁻¹ * X) = X := fun X => by
    rw [← mul_assoc, mul_inv_cancel₀ (hu0 x), one_mul]
  have hs : ∑ k, structureFunction he i j k x • gaugeTransform e u A k x =
      (u x)⁻¹ * (∑ k, structureFunction he i j k x • A k x) * u x +
        (u x)⁻¹ * ∑ k, structureFunction he i j k x • frameDeriv e k u x := by
    simp only [gaugeTransform, smul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  rw [curvature, curvature, extDeriv, extDeriv, hs, key, key, hc', Ring.lie_def, Ring.lie_def]
  simp only [gaugeTransform, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hG, neg_mul]
  abel

/-- The self-dual curvature of a gauge transform. -/
theorem selfDualCurvature_gaugeTransform {e : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {u : M → ℍ[ℝ]}
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu0 : ∀ x, u x ≠ 0) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i : Fin 3) (x : M) :
    selfDualCurvature he (gaugeTransform e u A) i x =
      (u x)⁻¹ * selfDualCurvature he A i x * u x := by
  simp only [selfDualCurvature, selfDual, curvature_gaugeTransform he hu hu0 hA, mul_add, add_mul]

end Curvature

end FurtherProofs.PropertyP
