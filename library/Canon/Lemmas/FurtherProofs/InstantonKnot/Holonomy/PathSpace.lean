/-
The transport over the unit interval as a function of the path, in the integral norm.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoundedDerivs
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportDependence

/-!
# The transport in the integral norm

Continuous functions on the unit interval with values in the quaternions are given the norm
`∫ ‖β‖`.  In this norm the transport along the imaginary part is a function with bounded
derivatives of all orders.

## Main definitions

* `FurtherProofs.InstantonKnot.PathSpace`: the continuous functions with the integral norm.
* `FurtherProofs.InstantonKnot.PathSpace.transport`: the transport.

## Main result

* `FurtherProofs.InstantonKnot.PathSpace.hasBoundedDerivs_transport`: its derivatives are
  bounded.
-/

open scoped ContDiff Quaternion Topology unitInterval
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- The continuous functions on the unit interval, with the norm `∫ ‖β‖`. -/
def PathSpace : Type := C(I, ℍ[ℝ])

namespace PathSpace

instance : AddCommGroup PathSpace := inferInstanceAs (AddCommGroup C(I, ℍ[ℝ]))

instance : Module ℝ PathSpace := inferInstanceAs (Module ℝ C(I, ℍ[ℝ]))

/-- The function. -/
def toMap : PathSpace ≃ₗ[ℝ] C(I, ℍ[ℝ]) := LinearEquiv.refl ℝ _

/-- The function continued to the line. -/
def extend (β : PathSpace) (s : ℝ) : ℍ[ℝ] := β.toMap (projIcc 0 1 zero_le_one s)

theorem continuous_extend (β : PathSpace) : Continuous β.extend :=
  β.toMap.continuous.comp continuous_projIcc

instance : Norm PathSpace := ⟨fun β => pathSize β.extend⟩

theorem norm_def (β : PathSpace) : ‖β‖ = pathSize β.extend := rfl

theorem core : NormedSpace.Core ℝ PathSpace where
  norm_nonneg β := pathSize_nonneg _
  norm_smul c β := by
    rw [norm_def, norm_def, pathSize, pathSize, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact norm_smul c (β.extend s)
  norm_triangle β γ := by
    rw [norm_def, norm_def, norm_def, pathSize, pathSize, pathSize,
      ← intervalIntegral.integral_add (β.continuous_extend.norm.intervalIntegrable _ _)
        (γ.continuous_extend.norm.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((β + γ).continuous_extend.norm.intervalIntegrable _ _)
      ((β.continuous_extend.norm.add γ.continuous_extend.norm).intervalIntegrable _ _)
      fun s _ => norm_add_le (β.extend s) (γ.extend s)
  norm_eq_zero_iff β := by
    constructor
    · intro h
      refine toMap.injective (ContinuousMap.ext fun s => ?_)
      by_contra hs
      refine (intervalIntegral.integral_pos zero_lt_one β.continuous_extend.norm.continuousOn
        (fun _ _ => norm_nonneg _) ⟨s, s.2, norm_pos_iff.2 ?_⟩).ne' h
      rwa [extend, projIcc_val]
    · rintro rfl
      exact (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s _ =>
        norm_zero (E := ℍ[ℝ])).trans intervalIntegral.integral_zero

instance : NormedAddCommGroup PathSpace := NormedAddCommGroup.ofCore core

instance : NormedSpace ℝ PathSpace := NormedSpace.ofCore core

theorem norm_toMap_apply_le (u : C(I, ℍ[ℝ])) (s : ℝ) :
    ‖u (projIcc 0 1 zero_le_one s)‖ ≤ ‖u‖ := u.norm_coe_le_norm _

/-- A path whose values are bounded by those of another. -/
theorem norm_le_mul {α β : PathSpace} {C : ℝ} (h : ∀ s, ‖α.extend s‖ ≤ C * ‖β.extend s‖) :
    ‖α‖ ≤ C * ‖β‖ := by
  rw [norm_def, norm_def, pathSize, pathSize, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    (α.continuous_extend.norm.intervalIntegrable _ _)
    ((β.continuous_extend.norm.const_mul C).intervalIntegrable _ _) fun s _ => h s

/-- The primitive of a path. -/
def primitive : PathSpace →L[ℝ] C(I, ℍ[ℝ]) :=
  LinearMap.mkContinuous (pathPrimitive.toLinearMap ∘ₗ toMap.toLinearMap) 1 fun β => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    rw [one_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm s.2.1).trans
      (norm_integral_le_pathSize β.continuous_extend s.2)

/-- The imaginary part of a path. -/
def im : PathSpace →L[ℝ] PathSpace :=
  LinearMap.mkContinuous (toMap.symm.toLinearMap ∘ₗ
    (imaginaryPart.compLeftContinuous ℝ I).toLinearMap ∘ₗ toMap.toLinearMap) 1 fun β =>
      norm_le_mul fun s => by
        rw [one_mul]
        exact norm_im_le (β.extend s)

/-- A path multiplied from the left by a continuous function. -/
def mulLeft : C(I, ℍ[ℝ]) →L[ℝ] PathSpace →L[ℝ] PathSpace :=
  LinearMap.mkContinuous₂ ((LinearMap.mul ℝ C(I, ℍ[ℝ])).compl₁₂ LinearMap.id toMap.toLinearMap
    |>.compr₂ toMap.symm.toLinearMap) 1 fun u β => norm_le_mul fun s => by
      rw [one_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_toMap_apply_le u s)
        (norm_nonneg _))

/-- A path multiplied from the right by a continuous function. -/
def mulRight : C(I, ℍ[ℝ]) →L[ℝ] PathSpace →L[ℝ] PathSpace :=
  LinearMap.mkContinuous₂ ((LinearMap.mul ℝ C(I, ℍ[ℝ])).flip.compl₁₂ LinearMap.id toMap.toLinearMap
    |>.compr₂ toMap.symm.toLinearMap) 1 fun u β => norm_le_mul fun s => by
      rw [one_mul, mul_comm ‖u‖]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_toMap_apply_le u s)
        (norm_nonneg _))

/-- The transport along the imaginary part of a path. -/
def transport (β : PathSpace) : C(I, ℍ[ℝ]) := transportMap β.toMap

/-- The derivative of the transport, as a function of the transport. -/
def transportDeriv (u : C(I, ℍ[ℝ])) : PathSpace →L[ℝ] C(I, ℍ[ℝ]) :=
  -(ContinuousLinearMap.mul ℝ C(I, ℍ[ℝ]) u ∘L primitive ∘L
    (mulLeft (conjugation.compLeftContinuous ℝ I u) ∘L mulRight u) ∘L im)

theorem primitive_apply (β : PathSpace) : primitive β = pathPrimitive β.toMap := rfl

theorem toMap_mulLeft (u : C(I, ℍ[ℝ])) (β : PathSpace) : (mulLeft u β).toMap = u * β.toMap := rfl

theorem toMap_mulRight (u : C(I, ℍ[ℝ])) (β : PathSpace) : (mulRight u β).toMap = β.toMap * u := rfl

theorem toMap_im (β : PathSpace) :
    (im β).toMap = imaginaryPart.compLeftContinuous ℝ I β.toMap := rfl

theorem transportDeriv_apply (u : C(I, ℍ[ℝ])) (α : PathSpace) :
    transportDeriv u α = transportMapDeriv u α.toMap := by
  have h1 : transportDeriv u α = -(u * primitive (mulLeft (conjugation.compLeftContinuous ℝ I u)
      (mulRight u (im α)))) := rfl
  have h2 : transportMapDeriv u α.toMap = -(u * pathPrimitive
      (conjugation.compLeftContinuous ℝ I u * imaginaryPart.compLeftContinuous ℝ I α.toMap * u)) :=
    rfl
  rw [h1, h2, primitive_apply, toMap_mulLeft, toMap_mulRight, toMap_im, mul_assoc]

theorem norm_transport_apply (β : PathSpace) (s : I) : ‖transport β s‖ = 1 :=
  (isImaginaryPath_continuedPath _).norm_transport s

/-- The transport is Lipschitz. -/
theorem norm_transport_sub_le (β γ : PathSpace) : ‖transport β - transport γ‖ ≤ ‖β - γ‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
  refine ((isImaginaryPath_continuedPath _).norm_transport_sub_le
    (isImaginaryPath_continuedPath _) s.2).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one
    (((isImaginaryPath_continuedPath _).continuous.sub
      (isImaginaryPath_continuedPath _).continuous).norm.intervalIntegrable _ _)
    ((β - γ).continuous_extend.norm.intervalIntegrable _ _) fun s _ => ?_
  refine Eq.trans_le ?_ (norm_im_le ((β - γ).extend s))
  exact congrArg norm (map_sub imaginaryPart (β.extend s) (γ.extend s)).symm

theorem continuous_transport : Continuous transport :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun β γ => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_transport_sub_le β γ).continuous

theorem contDiff_transportDeriv : ContDiff ℝ ∞ transportDeriv := by
  unfold transportDeriv
  fun_prop

/-- **The derivative of the transport.** -/
theorem hasFDerivAt_transport (β : PathSpace) :
    HasFDerivAt transport (transportDeriv (transport β)) β := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  have h1 : ∀ᶠ γ in 𝓝 β, ‖transportDeriv (transport γ) - transportDeriv (transport β)‖ < c := by
    have := (contDiff_transportDeriv.continuous.comp continuous_transport).continuousAt (x := β)
    filter_upwards [Metric.tendsto_nhds.1 this c hc] with γ hγ
    rw [dist_eq_norm] at hγ
    exact hγ
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with α hα
  have h2 (r : ℝ) : HasDerivAt (fun r : ℝ => transport (β + r • α) -
      r • transportDeriv (transport β) α)
        ((transportDeriv (transport (β + r • α)) - transportDeriv (transport β)) α) r := by
    have h3 : HasDerivAt (fun r : ℝ => β.toMap + r • α.toMap) α.toMap r := by
      simpa using ((hasDerivAt_id r).smul_const α.toMap).const_add β.toMap
    refine (((hasFDerivAt_transportMap _).comp_hasDerivAt r h3).sub
      ((hasDerivAt_id r).smul_const _)).congr_deriv ?_
    rw [one_smul, sub_apply, transportDeriv_apply (transport (β + r • α))]
    rfl
  have h4 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun r : ℝ => transport (β + r • α) - r • transportDeriv (transport β) α)
    (C := c * ‖α‖) (fun r _ => (h2 r).hasDerivWithinAt) fun r hr => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hball _ ?_).le (norm_nonneg α))
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg α) hr.2.le).trans_lt (mem_ball_zero_iff.1 hα)
  simp only [one_smul, zero_smul, add_zero, sub_zero] at h4
  rwa [sub_right_comm] at h4

/-- **All derivatives of the transport are bounded.** -/
theorem hasBoundedDerivs_transport (n : ℕ) : HasBoundedDerivs n transport := by
  have h1 (β : PathSpace) : ‖transport β‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun s => (norm_transport_apply β s).le
  induction n with
  | zero =>
    refine .of_forall (contDiff_zero.2 continuous_transport) fun m hm => ⟨1, fun β => ?_⟩
    rw [Nat.le_zero.1 hm, norm_iteratedFDeriv_zero]
    exact h1 β
  | succ n ih =>
    refine HasBoundedDerivs.succ hasFDerivAt_transport h1 ?_
    have h2 := HasBoundedDerivs.bilinear (ContinuousLinearMap.compL ℝ PathSpace PathSpace PathSpace)
      (ih.clm (mulLeft ∘L conjugation.compLeftContinuous ℝ I)) (ih.clm mulRight)
    have h3 := HasBoundedDerivs.clm (Z := PathSpace →L[ℝ] C(I, ℍ[ℝ]))
      (ContinuousLinearMap.compL ℝ PathSpace PathSpace C(I, ℍ[ℝ]) primitive)
      (h2.clm ((ContinuousLinearMap.compL ℝ PathSpace PathSpace PathSpace).flip im))
    have h4 := HasBoundedDerivs.clm (Z := C(I, ℍ[ℝ]) →L[ℝ] C(I, ℍ[ℝ]))
      (ContinuousLinearMap.mul ℝ C(I, ℍ[ℝ])) ih
    exact (HasBoundedDerivs.bilinear (W := PathSpace →L[ℝ] C(I, ℍ[ℝ]))
      (ContinuousLinearMap.compL ℝ PathSpace C(I, ℍ[ℝ]) C(I, ℍ[ℝ])) h4 h3).neg

end PathSpace

end FurtherProofs.InstantonKnot
