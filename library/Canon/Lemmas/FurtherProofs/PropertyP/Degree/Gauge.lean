/-
Gauge transformations and moved sums of transports.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.MovedSum
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge

/-!
# Gauge transformations and moved sums of transports

Gauge transformations commute with translations and rotations.  At a zero of a sum of transports
they multiply the derivatives of the moved sum by quaternions from both sides, which preserves the
orientation.

## Main results

* `FurtherProofs.PropertyP.sign_det_mul_mul`: products with quaternions from both sides.
* `FurtherProofs.PropertyP.IsPlaneMotion.isGaugeEquivalent_comp`: moved equivalent connections.
* `FurtherProofs.PropertyP.IsPlaneMotion.movedDeriv_gaugeTransform`: the derivatives at a zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The determinant of the products with a quaternion on the right. -/
theorem det_quaternionBasis_mul_right (p : ℍ[ℝ]) (w : Fin 4 → ℍ[ℝ]) :
    quaternionBasis.det (fun l => w l * p) = ‖p‖ ^ 4 * quaternionBasis.det w := by
  let S : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := conjugation.toLinearMap
  have hS : ∀ v : Fin 4 → ℍ[ℝ], quaternionBasis.det (fun l => star (v l)) =
      LinearMap.det S * quaternionBasis.det v := fun v => by
    rw [← Module.Basis.det_comp]
    rfl
  have h1 : LinearMap.det S * LinearMap.det S = 1 := by
    rw [← LinearMap.det_comp]
    have h2 : S ∘ₗ S = LinearMap.id := LinearMap.ext star_star
    rw [h2, LinearMap.det_id]
  have h2 : (fun l => w l * p) = fun l => star (star p * star (w l)) := funext fun l => by simp
  rw [h2, hS, det_quaternionBasis_mul, hS, norm_star, mul_left_comm, ← mul_assoc (LinearMap.det S),
    h1, one_mul]

/-- Products with quaternions preserve the orientation. -/
theorem sign_det_mul_mul {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) (w : Fin 4 → ℍ[ℝ]) :
    SignType.sign (quaternionBasis.det fun l => a * w l * b) =
      SignType.sign (quaternionBasis.det w) := by
  have h1 := norm_pos_iff.2 ha
  have h2 := norm_pos_iff.2 hb
  rw [det_quaternionBasis_mul_right _ fun l => a * w l, det_quaternionBasis_mul, ← mul_assoc,
    sign_mul, sign_pos (by positivity), one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A B : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]}
  {u : M → ℍ[ℝ]} {x₀ : M} {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}

/-- Zeros of the sums of transports of equivalent connections. -/
theorem IsTransportWeight.transportSum_eq_zero_iff [IsManifold I ∞ M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] (hw : IsTransportWeight γ w) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A) (hAB : IsGaugeEquivalent e q A B)
    {x : M} : transportSum q γ w B x = 0 ↔ transportSum q γ w A x = 0 := by
  obtain ⟨u, hu, rfl⟩ := hAB
  have h1 := ne_zero_of_mem_gaugeGroup hu
  rw [hw.transportSum_gaugeTransform ht he hA hu]
  simp [h1]

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)
include h

/-- Moved gauge transformations. -/
theorem comp_mem_gaugeGroup (hu : u ∈ gaugeGroup I q) (z : ℂ) :
    (fun x => u (μ z x)) ∈ gaugeGroup I q :=
  ⟨hu.1.comp (h.contMDiff_move z), fun x => hu.2.1 _, fun g x => by
    beta_reduce
    rw [← hu.2.2 g, h.smul]⟩

/-- Moved transforms are transforms of the moved connection. -/
theorem gaugeTransform_comp (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (z : ℂ) :
    (fun i x => gaugeTransform e u A i (μ z x)) =
      gaugeTransform e (fun x => u (μ z x)) fun i x => A i (μ z x) := by
  funext i x
  rw [gaugeTransform, gaugeTransform, h.frameDeriv_comp (hu.mdifferentiable (by simp) _)]

theorem isGaugeEquivalent_comp (hAB : IsGaugeEquivalent e q A B) (z : ℂ) :
    IsGaugeEquivalent e q (fun i x => A i (μ z x)) fun i x => B i (μ z x) := by
  obtain ⟨u, hu, rfl⟩ := hAB
  exact ⟨_, h.comp_mem_gaugeGroup hu z, (h.gaugeTransform_comp hu.1 z).symm⟩

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [FiniteDimensional ℝ E]
  (he : IsLocalFrameOn I E ∞ e univ) (hw : IsTransportWeight γ w) (ht : IsTwist e q)
  (hA : IsConnection I q A)
include he hw ht hA

/-- **Gauge transformations act on the moved sums of transports.** -/
theorem movedSum_gaugeTransform (hu : u ∈ gaugeGroup I q) (z : ℂ) (x : M) :
    movedSum q γ w μ (gaugeTransform e u A) z x =
      (u x)⁻¹ * movedSum q γ w μ A z x * u (μ z x₀) := by
  rw [movedSum, h.gaugeTransform_comp hu.1, hw.transportSum_gaugeTransform ht he
    (h.isConnection_comp hA z) (h.comp_mem_gaugeGroup hu z), h.move_neg]
  rfl

/-- **Gauge transformations and the derivatives** at a zero. -/
theorem movedDeriv_gaugeTransform (hu : u ∈ gaugeGroup I q) {y : M}
    (hy : transportSum q γ w A y = 0) (l : Fin 4) :
    movedDeriv e ρ q γ w μ (gaugeTransform e u A) y l =
      (u y)⁻¹ * movedDeriv e ρ q γ w μ A y l * u x₀ := by
  have h1 := h.movedSum_gaugeTransform he hw ht hA hu
  have h2 : transportSum q γ w (gaugeTransform e u A) = fun x =>
      (u x)⁻¹ * (transportSum q γ w A x * u x₀) := funext fun x => by
    rw [hw.transportSum_gaugeTransform ht he hA hu, mul_assoc]
  have h3 : DifferentiableAt ℝ (fun z => movedSum q γ w μ A z y) 0 :=
    ((h.contMDiff_movedSum hw hA).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) 0
  have h4 : DifferentiableAt ℝ (fun z => u (μ z x₀)) 0 :=
    (hu.1.comp (h.contMDiff.comp
      (contMDiff_id.prodMk contMDiff_const))).contDiff.differentiable (by simp) 0
  have h0 : movedSum q γ w μ A 0 y = 0 := (h.movedSum_zero y).trans hy
  have h5 : ∀ c, fderiv ℝ (fun z => movedSum q γ w μ (gaugeTransform e u A) z y) 0 c =
      (u y)⁻¹ * fderiv ℝ (fun z => movedSum q γ w μ A z y) 0 c * u x₀ := fun c => by
    have h5 := DFunLike.congr_fun
      ((h3.hasFDerivAt.const_mul (u y)⁻¹).fun_mul' h4.hasFDerivAt).fderiv c
    simp only [h1]
    refine h5.trans ?_
    simp [h0, h.zero]
  have h6 : frameDeriv e l (transportSum q γ w (gaugeTransform e u A)) y =
      (u y)⁻¹ * frameDeriv e l (transportSum q γ w A) y * u x₀ := by
    have hSd := (hw.contMDiff_transportSum (q := q) hA).mdifferentiable (by simp) y
    have hc : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun _ => u x₀) y := mdifferentiableAt_const
    have hSc : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun x => transportSum q γ w A x * u x₀) y :=
      hSd.mul hc
    rw [h2, frameDeriv_fun_mul e l ((inv_mem_gaugeGroup hu).1.mdifferentiable (by simp) y) hSc,
      frameDeriv_fun_mul e l hSd hc, hy, frameDeriv_fun_const]
    simp [mul_assoc]
  rw [movedDeriv, movedDeriv, h5, h6, mul_add, add_mul]

end IsPlaneMotion

end FurtherProofs.PropertyP
