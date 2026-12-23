/-
The energy identity of perturbed anti-self-dual connections on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.SliceCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderConnection

/-!
# The energy identity on a cylinder

Let `B` be a connection on a part of the cylinder `ℝ × N` over a closed three-manifold, which solves
the equation of anti-self-duality perturbed by `ρ S`, where `S` is the gradient of a function `h` of
the connections on `N` and `ρ` a function of the time.  Then the charge of a slice is the square of
the mixed part of the curvature and `ρ` times the derivative of `h` along the slices.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.hasDerivAt_function`: the derivative of `h`.
* `FurtherProofs.PropertyP.IsConnectionOver.integral_chargeDensity`: the charge of a slice.
* `FurtherProofs.PropertyP.IsConnectionOver.integral_mixed_add`: the energy identity.
* `FurtherProofs.PropertyP.IsConnectionOver.integral_mixed_le`: the energy between two times.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.InstantonKnot (exists_contDiff_eventuallyEq_id)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {S : Set ℝ}

namespace IsConnectionOver

variable (hB : IsConnectionOver J q S B)
include hB

variable [FiniteDimensional ℝ E] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
  [CompactSpace N] {f : Fin 3 → (y : N) → TangentSpace J y} (hf : IsLocalFrameOn J E ∞ f univ)

/-- **The mixed part of the curvature.** -/
theorem curvature_zero_succ (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) (i : Fin 3) (y : N) :
    curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) =
      deriv (fun s => B i.succ (s, y)) t -
        covDeriv f (fun i y => B i.succ (t, y)) (fun y => B 0 (t, y)) i y := by
  obtain ⟨φ, hφ, hφS, hφt⟩ := exists_contDiff_eventuallyEq_id hS ht
  have h1 : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : ℝ × N => B k (φ z.1, z.2) :=
    fun k z => (hB.contMDiffAt k (φ z.1, z.2) (hφS z.1)).comp z (f := fun z : ℝ × N => (φ z.1, z.2))
      ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  have h2 : ∀ k, (fun z : ℝ × N => B k (φ z.1, z.2)) =ᶠ[𝓝 (t, y)] B k := fun k => by
    filter_upwards [continuous_fst.continuousAt.eventually hφt] with z hz
    rw [hz, id]
  have h3 := curvature_cylinderFrame_zero_succ hf h1 i t y
  have h4 : φ t = t := hφt.eq_of_nhds
  have h5 : (fun s => B i.succ (φ s, y)) =ᶠ[𝓝 t] fun s => B i.succ (s, y) := by
    filter_upwards [hφt] with s hs
    rw [hs, id]
  rw [curvature_congr _ h2] at h3
  simpa only [h4, h5.deriv_eq] using h3

/-- The mixed part of the curvature is continuous on the slices. -/
theorem continuous_curvature_zero_succ (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) (i : Fin 3) :
    Continuous fun y => curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) := by
  obtain ⟨φ, hφ, hφS, hφt⟩ := exists_contDiff_eventuallyEq_id hS ht
  have h0 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => B 0 (t, y) := fun y =>
    (hB.contMDiffAt 0 (t, y) ht).comp y (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have h1 := (((hB.isConnectionPath hφ hφS).velocity).isConnection t i).1.continuous
  have h2 : Continuous fun y => B i.succ (t, y) := by
    have h := ((hB.isConnectionPath hφ hφS).isConnection t i).1.continuous
    rwa [hφt.eq_of_nhds] at h
  have h3 (y) : deriv (fun s => B i.succ (φ s, y)) t = deriv (fun s => B i.succ (s, y)) t := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hφt] with s hs
    rw [hs, id]
  simp only [h3] at h1
  simp only [hB.curvature_zero_succ hf hS ht]
  exact h1.sub ((contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn hf i) h0).continuous.add
      ((h2.mul h0.continuous).sub (h0.continuous.mul h2)))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] {hf}

variable (P : SliceTerm hf q)

/-- **The derivative of the function of a slice term** along the slices. -/
theorem hasDerivAt_function (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => P.function fun i y => B i.succ (s, y))
      (∫ y, ∑ i, ⟪P.toFun (fun i y => B i.succ (t, y)) i y,
        curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)⟫ ∂frameVolume f) t := by
  obtain ⟨φ, hφ, hφS, hφt⟩ := exists_contDiff_eventuallyEq_id hS ht
  have h0 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => B 0 (t, y) := fun y =>
    (hB.contMDiffAt 0 (t, y) ht).comp y (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have h1 := P.hasDerivAt_function_sub_covDeriv (hB.isConnectionPath hφ hφS) t h0
  have h4 : φ t = t := hφt.eq_of_nhds
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hφt] with s hs
    rw [hs, id]
  · refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => ?_)
    have h5 : (fun s => B i.succ (φ s, y)) =ᶠ[𝓝 t] fun s => B i.succ (s, y) := by
      filter_upwards [hφt] with s hs
      rw [hs, id]
    simp only [hB.curvature_zero_succ hf hS ht, h4, h5.deriv_eq]

/-- **The charge of a slice** of a solution. -/
theorem integral_chargeDensity (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) {c : ℝ}
    (h : ∀ i y, curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) +
      curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ (t, y) +
        c • P.toFun (fun i y => B i.succ (t, y)) i y = 0) :
    ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y) ∂frameVolume f =
      (∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2
        ∂frameVolume f) + c * deriv (fun s => P.function fun i y => B i.succ (s, y)) t := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨φ, hφ, hφS, hφt⟩ := exists_contDiff_eventuallyEq_id hS ht
  have h1 (i) := hB.continuous_curvature_zero_succ hf hS ht i
  have h2 (i) : Continuous (P.toFun (fun i y => B i.succ (t, y)) i) := by
    have h := (P.isConnection ((hB.isConnectionPath hφ hφS).isConnection t) i).1.continuous
    rwa [hφt.eq_of_nhds] at h
  have hi {F : N → ℝ} (hF : Continuous F) : Integrable F (frameVolume f) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : Integrable (fun y => ∑ i : Fin 3,
      ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2) (frameVolume f) :=
    hi (continuous_finsetSum _ fun i _ => (h1 i).norm.pow 2)
  have h4 : Integrable (fun y => c * ∑ i, ⟪P.toFun (fun i y => B i.succ (t, y)) i y,
      curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)⟫) (frameVolume f) :=
    hi (continuous_const.mul (continuous_finsetSum _ fun i _ => (h2 i).inner (h1 i)))
  rw [(hB.hasDerivAt_function P hS ht).deriv, ← integral_const_mul, ← integral_add h3 h4]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [chargeDensity, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h5 := h i y
  rw [add_right_comm, add_eq_zero_iff_eq_neg'] at h5
  rw [h5, inner_neg_right, neg_neg, inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right,
    real_inner_comm]

variable (hS : IsOpen S) {a b : ℝ} (hab : a ≤ b) (habS : Icc a b ⊆ S) {ρ : ℝ → ℝ}
  (hρ : ContDiff ℝ 1 ρ) (h : ∀ t ∈ Icc a b, ∀ i y,
    curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) +
      curvature (isLocalFrameOn_cylinderFrame hf) B (i + 1).succ (i + 2).succ (t, y) +
        ρ t • P.toFun (fun i y => B i.succ (t, y)) i y = 0)
include hS hab habS hρ h

/-- **The energy identity** on a part of the cylinder. -/
theorem integral_mixed_add :
    (∫ t in a..b, ∫ y, ∑ i : Fin 3,
        ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f) +
          (ρ b * P.function (fun i y => B i.succ (b, y)) -
            ρ a * P.function fun i y => B i.succ (a, y)) =
      (∫ t in a..b, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y)
        ∂frameVolume f) + ∫ t in a..b, deriv ρ t * P.function fun i y => B i.succ (t, y) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have h0 (i k) (p : ℝ × N) (hp : p.1 ∈ Icc a b) := hB.continuousAt_curvature hf hS (habS hp) i k
  have h1 : IntervalIntegrable (fun t => ∫ y, ∑ i : Fin 3,
      ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f)
        volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (integrable_restrict_prod hf fun p hp => tendsto_finsetSum _ fun i _ =>
      (h0 0 _ p hp).norm.pow 2).integral_prod_left
  have h2 : IntervalIntegrable (fun t => ∫ y,
      chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y) ∂frameVolume f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (integrable_restrict_prod hf fun p hp =>
      (tendsto_finsetSum _ fun i _ => (h0 _ _ p hp).inner (h0 _ _ p hp)).neg).integral_prod_left
  set w : ℝ → ℝ := fun s => P.function fun i y => B i.succ (s, y)
  have hw (t) (ht : t ∈ Icc a b) : HasDerivAt w (deriv w t) t :=
    (hB.hasDerivAt_function P hS (habS ht)).differentiableAt.hasDerivAt
  have hρi : IntervalIntegrable (fun t => deriv ρ t * w t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (hρ.continuous_deriv le_rfl).continuousOn.mul
      fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have h3 := h2.sub h1
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t => ρ t * w t) (f' := fun t => deriv ρ t * w t + ((∫ y,
      chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y) ∂frameVolume f) -
        ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2
          ∂frameVolume f)) (fun t ht => by
      rw [uIcc_of_le hab] at ht
      refine ((hρ.differentiable one_ne_zero t).hasDerivAt.mul (hw t ht)).congr_deriv ?_
      rw [hB.integral_chargeDensity P hS (habS ht) (h t ht), add_sub_cancel_left]) (hρi.add h3)
  rw [intervalIntegral.integral_add hρi h3, intervalIntegral.integral_sub h2 h1] at h4
  linarith

/-- **The energy on a part of the cylinder.**  The charge bounds the square of the mixed part of the
curvature, up to the bound `β` of the function of the slice term. -/
theorem integral_mixed_le (hρm : Monotone ρ) (hρ0 : 0 ≤ ρ a) {β : ℝ}
    (hβ : ∀ A, IsConnection J q A → |P.function A| ≤ β) :
    ∫ t in a..b, ∫ y, ∑ i : Fin 3,
        ‖curvature (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f ≤
      (∫ t in a..b, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, y)
        ∂frameVolume f) + 2 * β * ρ b := by
  have h1 := hB.integral_mixed_add P hS hab habS hρ h
  set w : ℝ → ℝ := fun s => P.function fun i y => B i.succ (s, y)
  have hwβ (t) (ht : t ∈ Icc a b) : |w t| ≤ β := by
    obtain ⟨φ, hφ, hφS, hφt⟩ := exists_contDiff_eventuallyEq_id hS (habS ht)
    have h3 := (hB.isConnectionPath hφ hφS).isConnection t
    rw [hφt.eq_of_nhds] at h3
    exact hβ _ h3
  have hρc : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have h5 : ∫ t in a..b, deriv ρ t * w t ≤ β * (ρ b - ρ a) := by
    rw [← intervalIntegral.integral_deriv_eq_sub (fun t _ => hρ.differentiable one_ne_zero t)
      (hρc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (ContinuousOn.intervalIntegrable ?_)
      ((hρc.const_mul β).intervalIntegrable _ _) fun t ht => ?_
    · rw [uIcc_of_le hab]
      exact hρc.continuousOn.mul fun t ht =>
        (hB.hasDerivAt_function P hS (habS ht)).continuousAt.continuousWithinAt
    · rw [mul_comm β]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hwβ t ht)) hρm.deriv_nonneg
  have h6 := abs_le.1 (hwβ a (left_mem_Icc.2 hab))
  have h7 := abs_le.1 (hwβ b (right_mem_Icc.2 hab))
  have h8 := hρm hab
  nlinarith [mul_le_mul_of_nonneg_left h6.2 hρ0, mul_le_mul_of_nonneg_left h7.1 (hρ0.trans h8)]

end IsConnectionOver

end FurtherProofs.PropertyP
