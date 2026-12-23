/-
Estimates for the linearised operator on paths of pairs with compact support.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator.SquareEstimate

/-!
# Paths of pairs with compact support

A smooth path of pairs with compact support in time is bounded with all its derivatives.  Along it
the derivative in time and the extended Hessian are bounded in square mean, with weights, by the
operator `d/dt - T + K(t)` and the path itself.

## Main results

* `FarTopology.InstantonClosed.Cylinder.mem_sections_of_hasCompactSupport`: they are sections.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.integral_norm_sq_add_le`: **the estimate.**
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed Real
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- Compact support on the line. -/
theorem hasCompactSupport_iff_abs {E : Type*} [Zero E] {f : ℝ → E} :
    HasCompactSupport f ↔ ∃ R, ∀ t, R < |t| → f t = 0 := by
  refine ⟨fun h => ?_, fun ⟨R, hR⟩ => .intro (isCompact_Icc (a := -R) (b := R))
    fun t ht => hR t (not_le.1 fun h => ht (abs_le.1 h))⟩
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.exists_norm_le
  exact ⟨R, fun t ht => image_eq_zero_of_notMem_tsupport fun h0 => (hR t h0).not_gt ht⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A₀ : Form M} (hA : IsConnection A₀)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Decaying sections are bounded. -/
theorem isBddPairPath_of_mem {u : PairPath M} (hu : u ∈ sections e) : IsBddPairPath e u := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hu
  simpa [weightExponent] using
    isBddPairPath_exp_smul_of_le (a' := 0) (b' := 0) (neg_nonpos.2 hδ.le) hδ.le hb

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Smooth paths with compact support are decaying sections. -/
theorem mem_sections_of_hasCompactSupport {u : PairPath M} (hu : u ∈ smoothPaths M)
    (hs : HasCompactSupport u) : u ∈ sections e :=
  let ⟨_, hR⟩ := hasCompactSupport_iff_abs.1 hs
  mem_sections_of_eq_zero hu hR

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The derivative in time of a path with compact support has compact support. -/
theorem hasCompactSupport_timeDeriv {u : PairPath M} (hs : HasCompactSupport u) :
    HasCompactSupport (timeDeriv u) := by
  refine hs.mono' fun t ht => by_contra fun h => ht ?_
  have h0 := notMem_tsupport_iff_eventuallyEq.1 h
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (h0.mono fun s hs => by simp [hs])).deriv
  · exact ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (h0.mono fun s hs => by simp [hs])).deriv

namespace IsBddPairPath

variable {u : PairPath M}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Where the path is zero its field is zero. -/
theorem fieldPath_eq_zero (hu : IsBddPairPath e u) {t : ℝ} (ht : u t = 0) : hu.fieldPath t = 0 :=
  toPair_injective (by rw [hu.toPair_fieldPath, ht, map_zero])

include hA in
/-- The path is continuous in square mean. -/
theorem continuous_coe_fieldPath (hu : IsBddPairPath e u) :
    Continuous fun t => (hu.fieldPath t : Completion (PairFields e)) :=
  hu.continuous_embed_fieldPath hA 0

/-- The image under the extended Hessian is differentiable in square mean. -/
theorem hasDerivAt_extendedHessianEnd (hu : IsBddPairPath e u) (t : ℝ) :
    HasDerivAt (fun s => (extendedHessianEnd hA (hu.fieldPath s) : Completion (PairFields e)))
      (extendedHessianEnd hA (hu.timeDeriv.fieldPath t) : PairFields e) t := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  have h (x : PairFields e) : (extendedHessianEnd hA x : Completion (PairFields e)) =
      hT.embed 1 x + hT.shiftConst • hT.embed 0 x := by
    rw [SpectralFlow.SolvableOperator.embed_apply, pow_one,
      SpectralFlow.SolvableOperator.shiftEquiv_apply, SpectralFlow.SolvableOperator.embed_zero,
      ← Completion.coe_smul, ← Completion.coe_add, sub_add_cancel]
  simp only [h]
  exact (hu.hasDerivAt_fieldPath hA 1 t).fun_add ((hu.hasDerivAt_fieldPath hA 0 t).fun_const_smul _)

/-- Paths with compact support are square integrable to the first order for all weights. -/
theorem integrable_norm_sq_add (hu : IsBddPairPath e u) (hs : HasCompactSupport u) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : Integrable fun t => exp (φ t) ^ 2 * (‖hu.fieldPath t‖ ^ 2 +
      (‖hu.timeDeriv.fieldPath t‖ ^ 2 + ‖extendedHessianEnd hA (hu.fieldPath t)‖ ^ 2)) := by
  have h1 := (hu.continuous_coe_fieldPath hA).norm
  have h2 := (hu.timeDeriv.continuous_coe_fieldPath hA).norm
  have h3 := (continuous_iff_continuousAt.2 fun t =>
    (hu.hasDerivAt_extendedHessianEnd hA t).continuousAt).norm
  simp only [Completion.norm_coe] at h1 h2 h3
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.intro (hs.isCompact.union (hasCompactSupport_timeDeriv hs).isCompact)
      fun t ht => ?_)
  rw [mem_union, not_or] at ht
  rw [hu.fieldPath_eq_zero (image_eq_zero_of_notMem_tsupport ht.1),
    hu.timeDeriv.fieldPath_eq_zero (image_eq_zero_of_notMem_tsupport ht.2)]
  simp

include hA in
/-- Paths with compact support are square integrable for all weights. -/
theorem integrable_norm_sq (hu : IsBddPairPath e u) (hs : HasCompactSupport u) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : Integrable fun t => exp (φ t) ^ 2 * ‖hu.fieldPath t‖ ^ 2 := by
  have h1 := (hu.continuous_coe_fieldPath hA).norm
  simp only [Completion.norm_coe] at h1
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (hs.mono fun t ht h0 => ht (by
    simp [hu.fieldPath_eq_zero h0]))

end IsBddPairPath

include hA in
/-- Decaying sections are square integrable. -/
theorem integrable_norm_sq_of_mem {u : PairPath M} (h : u ∈ sections e) :
    Integrable fun t => ‖(isBddPairPath_of_mem h).fieldPath t‖ ^ 2 := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 h
  obtain ⟨C, hC⟩ := hb.exists_norm_embed_le hA 0
  have hu := isBddPairPath_of_mem h
  have hc := (hu.continuous_coe_fieldPath hA).norm
  simp only [Completion.norm_coe] at hc
  refine ((integrable_exp_neg_abs_time (by positivity : 0 < 2 * δ)).const_mul
    ((exp δ * C) ^ 2)).mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun t => ?_)
  have h1 : hb.fieldPath t = exp (weightExponent (-δ) δ t) • hu.fieldPath t := toPair_injective (by
    rw [map_smul, hb.toPair_fieldPath, hu.toPair_fieldPath])
  have h2 := hC t
  rw [SpectralFlow.SolvableOperator.embed_zero, Completion.norm_coe, h1, norm_smul,
    norm_of_nonneg (exp_pos _).le] at h2
  have h3 : δ * |t| - δ ≤ weightExponent (-δ) δ t := by
    rcases le_total t 0 with ht | ht
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := δ) ht)
      rw [abs_neg, abs_of_pos hδ] at this
      rw [abs_of_nonpos ht]
      linarith
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -δ) (b := δ) ht)
      rw [abs_of_pos hδ] at this
      rw [abs_of_nonneg ht]
      linarith
  have h4 := (mul_le_mul_of_nonneg_right (exp_le_exp.2 h3) (norm_nonneg (hu.fieldPath t))).trans h2
  have h5 : ‖hu.fieldPath t‖ ≤ exp δ * C * exp (-δ * |t|) := by
    have h6 := mul_le_mul_of_nonneg_left h4 (exp_pos (δ - δ * |t|)).le
    rw [← mul_assoc, ← exp_add, sub_add_sub_cancel, sub_self, exp_zero, one_mul] at h6
    refine h6.trans_eq ?_
    rw [sub_eq_add_neg, exp_add, neg_mul]
    ring
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  rw [norm_of_nonneg (sq_nonneg _)]
  refine h6.trans_eq ?_
  rw [mul_pow, ← exp_nat_mul]
  congr 2
  push_cast
  ring

namespace IsZeroOrderPath

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- **The estimate of first order.** -/
theorem integral_norm_sq_add_le (hK : IsZeroOrderPath hA K B) {u : PairPath M}
    (hu : IsBddPairPath e u) (hs : HasCompactSupport u) {φ d : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : Continuous d) {m : ℝ} (hm : ∀ t, |d t| ≤ m) :
    ∫ t, exp (φ t) ^ 2 * (‖hu.fieldPath t‖ ^ 2 + (‖hu.timeDeriv.fieldPath t‖ ^ 2 +
        ‖extendedHessianEnd hA (hu.fieldPath t)‖ ^ 2)) ≤
      6 * mass φ (fun t => hu.timeDeriv.fieldPath t + K t (hu.fieldPath t) -
        extendedHessianEnd hA (hu.fieldPath t)) +
        (8 * m ^ 2 + 6 * ‖B‖ ^ 2 + 1) * mass φ hu.fieldPath := by
  have hps : HasCompactSupport fun t => (hu.fieldPath t : Completion (PairFields e)) :=
    hs.mono fun t ht h0 => ht (by simp [hu.fieldPath_eq_zero h0, Completion.coe_zero])
  have hTs : HasCompactSupport fun t => (extendedHessianEnd hA (hu.fieldPath t) :
      Completion (PairFields e)) :=
    hs.mono fun t ht h0 => ht (by simp [hu.fieldPath_eq_zero h0, Completion.coe_zero])
  have h := integral_exp_norm_sq_add_le (hu.hasDerivAt_fieldPath hA 0)
    (hu.hasDerivAt_extendedHessianEnd hA) (hu.timeDeriv.continuous_coe_fieldPath hA) hps hTs
    (fun t => by
      simp only [SpectralFlow.SolvableOperator.embed_zero]
      rw [Completion.inner_coe, Completion.inner_coe, ← isSymmetric_extendedHessianEnd hA,
        real_inner_comm])
    hφ hd hm (z := fun t => B t (hu.fieldPath t))
    (B.continuous.clm_apply (hu.continuous_coe_fieldPath hA)) (b := ‖B‖)
    fun t => (B t).le_of_opNorm_le (B.norm_coe_le_norm t) _
  simpa only [mass, hK.apply_coe, SpectralFlow.SolvableOperator.embed_zero, ← Completion.coe_add,
    ← Completion.coe_sub, Completion.norm_coe] using h

end IsZeroOrderPath

end FarTopology.InstantonClosed.Cylinder
