/-
The second variation of the function of a layer of loops at the trivial connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The second variation at the trivial connection

The second derivative of the mean of the real part of the holonomy at zero is minus the mean square
of the periods round the loops.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.speed_mul_integral_inner_deriv_zero`: the formula.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}

namespace LoopLayer

variable {L : LoopLayer he q} {a : Fin 3 → N → ℍ[ℝ]} {x : N}

variable (L) in
/-- The first variation of the holonomy of the trivial connection. -/
theorem holonomyDeriv_zero (a : Fin 3 → N → ℍ[ℝ]) (x : N) :
    L.holonomyDeriv 0 a x = -∫ s in (0 : ℝ)..1, L.along a x s := by
  have h : L.along 0 x = 0 := funext fun s => by simp [along]
  rw [holonomyDeriv, h, transportDeriv_const_zero]

/-- The period round a loop does not depend on the point of the loop. -/
theorem integral_along_flow (hq : ∀ g, q g ≠ 0) (ha : IsConnection I q a) (hx : x ∈ L.region)
    (s : ℝ) : ∫ r in (0 : ℝ)..1, L.along a (L.flow s x) r = ∫ r in (0 : ℝ)..1, L.along a x r := by
  have h := Periodic.intervalIntegral_add_eq (periodic_along hq ha hx) s 0
  rw [along_flow hx, intervalIntegral.integral_comp_add_left (L.along a x), add_zero, h, zero_add]

variable [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

variable (L) in
/-- **The second variation at the trivial connection.** -/
theorem speed_mul_integral_inner_deriv_zero (ht : IsTwist e q) (ha : IsConnection I q a) :
    L.speed * ∫ x, ∑ i, ⟪(L.sliceTerm ht).deriv 0 a i x, a i x⟫ ∂frameVolume e =
      -∫ x, L.weight x * ‖∫ s in (0 : ℝ)..1, L.along a x s‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 : IsConnection I q (0 : Fin 3 → N → ℍ[ℝ]) := fun i =>
    ⟨contMDiff_const, fun x => rfl, fun g x => by simp⟩
  have hre : ∀ x ∈ L.region, (L.holonomyDeriv 0 a x).re = 0 := fun x hx => by
    have hp := isImaginaryPath_along ha hx
    have h := realPart.intervalIntegral_comp_comm
      (hp.continuous.intervalIntegrable (μ := volume) 0 1)
    simp only [realPart_apply, hp.re, intervalIntegral.integral_zero] at h
    rw [L.holonomyDeriv_zero, Quaternion.re_neg, ← h, neg_zero]
  have h1 : Integrable (fun x => L.weight x * ‖∫ s in (0 : ℝ)..1, L.along a x s‖ ^ 2)
      (frameVolume e) := by
    have hd := fun z hz => contMDiffAt_holonomyDeriv (L := L) (z := z) h0.path ha.path hz
    have hc := (L.contMDiff_weight_smul (F := fun z => L.holonomyDeriv 0 a z.2 *
      L.holonomyDeriv 0 a z.2) fun z hz => contDiff_mul.contMDiff.contMDiffAt.comp z
        ((hd z hz).prodMk_space (hd z hz))).continuous.comp (Continuous.prodMk_right 0)
    refine ((realPart.continuous.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).neg.congr (.of_forall fun x => ?_)
    by_cases hx : x ∈ L.region
    · have h : ‖∫ s in (0 : ℝ)..1, L.along a x s‖ ^ 2 =
          Quaternion.normSq (L.holonomyDeriv 0 a x) := by
        rw [← norm_neg, ← L.holonomyDeriv_zero, sq, Quaternion.normSq_eq_norm_mul_self]
      simp [h, Quaternion.normSq_def', realPart_apply, hre x hx]
      ring
    · simp [realPart_apply, L.weight_eq_zero hx]
  have h3 : ∀ x, ∑ i, ⟪(L.sliceTerm ht).deriv 0 a i x, a i x⟫ =
      L.weight x * ⟪L.holonomyDeriv 0 a x, a L.direction x⟫ := fun x => by
    have h : ∀ i, (L.sliceTerm ht).deriv 0 a i x =
      if i = L.direction then L.weight x • (L.holonomyDeriv 0 a x).im else 0 := fun i => rfl
    rw [Finset.sum_eq_single L.direction (fun i _ hi => by simp [h, hi]) (by simp), h, if_pos rfl,
      real_inner_smul_left, Quaternion.inner_def, Quaternion.inner_def]
    simp [(ha L.direction).2.1 x]
  have h2 : Integrable (fun x => ∑ i, ⟪(L.sliceTerm ht).deriv 0 a i x, a i x⟫) (frameVolume e) :=
    (continuous_finsetSum _ fun i _ => (((L.sliceTerm ht).isConnectionPath_deriv h0.path
      ha.path).isConnection 0 i).1.continuous.inner
        (ha i).1.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [eq_neg_iff_add_eq_zero, ← integral_const_mul, ← integral_add (h2.const_mul _) h1]
  refine L.integral_eq_zero ((h2.const_mul _).add h1) (fun x hx => ?_) fun x hx => ?_
  · simp [h3, L.weight_eq_zero hx]
  · set P := ∫ s in (0 : ℝ)..1, L.along a x s with hP
    have h : ∀ s, L.speed * ∑ i, ⟪(L.sliceTerm ht).deriv 0 a i (L.flow s x), a i (L.flow s x)⟫ +
        L.weight (L.flow s x) * ‖∫ r in (0 : ℝ)..1, L.along a (L.flow s x) r‖ ^ 2 =
        L.weight x * (‖P‖ ^ 2 - ⟪P, L.along a x s⟫) := fun s => by
      rw [h3, L.holonomyDeriv_zero, integral_along_flow ht.ne_zero ha hx, L.weight_flow s hx, ← hP,
        along, real_inner_smul_right, inner_neg_left]
      ring
    simp only [h]
    have h4 := (innerSL ℝ P).intervalIntegral_comp_comm
      ((isImaginaryPath_along ha hx).continuous.intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_const.inner (isImaginaryPath_along ha hx).continuous).intervalIntegrable _ _)]
    simp only [innerSL_apply_apply] at h4
    rw [h4, real_inner_self_eq_norm_sq]
    simp

end LoopLayer

end FurtherProofs.PropertyP
