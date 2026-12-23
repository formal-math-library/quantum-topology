/-
The second variation along the slices is bounded by the mixed part of the exterior derivative.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.IncreasingWeight
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SecondVariation

/-!
# The change of the second variation along the slices

The change of the second variation at `0` of a slice term along the slices of a one-form on a
cylinder is bounded by the squares of the derivative of the term and of the mixed part of the
exterior derivative.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.secondVariation_sub_le`: the change.
* `FurtherProofs.PropertyP.IsConnectionOver.neg_integral_mul_le`: the integral of the derivative
  with an increasing weight.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [BoundarylessManifold J N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}

/-- Integrals over the slices are integrable in time. -/
theorem intervalIntegrable_integral (hf : IsLocalFrameOn J E ∞ f univ) {F : ℝ × N → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hF : ∀ p : ℝ × N, p.1 ∈ Icc s t → ContinuousAt F p) :
    IntervalIntegrable (fun r => ∫ y, F (r, y) ∂frameVolume f) volume s t := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hc : ContinuousOn F (Icc s t ×ˢ (univ : Set N)) := fun p hp =>
    (hF p hp.1).continuousWithinAt
  have hi : IntegrableOn F (Ioc s t ×ˢ (univ : Set N))
      ((volume : Measure ℝ).prod (frameVolume f)) :=
    IntegrableOn.mono_set (hc.integrableOn_compact (isCompact_Icc.prod isCompact_univ))
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hi.integral_prod_left

omit [BoundarylessManifold J N] [T2Space N] in
/-- The integral of a product is bounded by the squares. -/
theorem two_mul_abs_integral_inner_le (hf : IsLocalFrameOn J E ∞ f univ) {u v : Fin 3 → N → ℍ[ℝ]}
    (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i)) {l : ℝ} (hl : 0 < l) :
    |2 * ∫ y, ∑ i, ⟪u i y, v i y⟫ ∂frameVolume f| ≤ l * (∫ y, ∑ i, ‖u i y‖ ^ 2 ∂frameVolume f) +
      l⁻¹ * ∫ y, ∑ i, ‖v i y‖ ^ 2 ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hi : ∀ {F : N → ℝ}, Continuous F → Integrable F (frameVolume f) := fun hF =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun y => ∑ i, ‖u i y‖ ^ 2) (frameVolume f) :=
    hi (continuous_finsetSum _ fun i _ => (hu i).norm.pow 2)
  have h2 : Integrable (fun y => ∑ i, ‖v i y‖ ^ 2) (frameVolume f) :=
    hi (continuous_finsetSum _ fun i _ => (hv i).norm.pow 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul _) (h2.const_mul _)]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi (continuous_const.mul
    (continuous_finsetSum _ fun i _ => (hu i).inner (hv i))).abs) ((h1.const_mul _).add
      (h2.const_mul _)) fun y => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_two]
  have h3 := abs_real_inner_le_norm (u i y) (v i y)
  have h4 : 2 * (‖u i y‖ * ‖v i y‖) ≤ l * ‖u i y‖ ^ 2 + l⁻¹ * ‖v i y‖ ^ 2 := by
    have h5 : l * ‖u i y‖ ^ 2 + l⁻¹ * ‖v i y‖ ^ 2 - 2 * (‖u i y‖ * ‖v i y‖) =
        l⁻¹ * (l * ‖u i y‖ - ‖v i y‖) ^ 2 := by
      field_simp
      ring
    have h6 : 0 ≤ l⁻¹ * (l * ‖u i y‖ - ‖v i y‖) ^ 2 := by positivity
    linarith
  linarith

namespace IsConnectionOver

variable {B : Fin 4 → ℝ × N → ℍ[ℝ]} {O : Set ℝ} (hB : IsConnectionOver J q O B) (hO : IsOpen O)
  (ht : IsTwist f q) {s t : ℝ} (hst : s ≤ t) (hstO : Icc s t ⊆ O)
include hB hO

omit [BoundarylessManifold J N] [T2Space N] in
/-- The derivatives of the second variation are bounded by the squares. -/
theorem two_mul_abs_integral_inner_le (S : SliceTerm hf q) {r : ℝ} (hr : r ∈ O) {l : ℝ}
    (hl : 0 < l) : |2 * ∫ y, ∑ i, ⟪S.deriv 0 (fun i y => B i.succ (r, y)) i y,
        extDeriv (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (r, y)⟫ ∂frameVolume f| ≤
      l * (∫ y, ∑ i, ‖S.deriv 0 (fun i y => B i.succ (r, y)) i y‖ ^ 2 ∂frameVolume f) +
        l⁻¹ * ∫ y, ∑ i : Fin 3, ‖extDeriv (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (r, y)‖ ^ 2
          ∂frameVolume f :=
  FurtherProofs.PropertyP.two_mul_abs_integral_inner_le hf
    (fun i => continuous_iff_continuousAt.2 fun y => (hB.continuousAt_deriv hO S (p := (r, y)) hr
      i).comp (Continuous.prodMk_right r).continuousAt)
    (fun i => continuous_iff_continuousAt.2 fun y => (hB.continuousAt_extDeriv hf hO
      (p := (r, y)) hr 0 i.succ).comp (Continuous.prodMk_right r).continuousAt) hl

include ht hst hstO

/-- **The change of the second variation** along the slices. -/
theorem secondVariation_sub_le (S : SliceTerm hf q) (h0 : S.toFun 0 = 0) {r r' : ℝ}
    (hr : r ∈ Icc s t) (hr' : r' ∈ Icc s t) {l : ℝ} (hl : 0 < l) :
    (S.secondVariation fun i y => B i.succ (r, y)) -
        (S.secondVariation fun i y => B i.succ (r', y)) ≤
      l * (∫ r in s..t, ∫ y, ∑ i, ‖S.deriv 0 (fun i y => B i.succ (r, y)) i y‖ ^ 2 ∂frameVolume f) +
        l⁻¹ * ∫ r in s..t, ∫ y, ∑ i : Fin 3,
          ‖extDeriv (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (r, y)‖ ^ 2 ∂frameVolume f := by
  have hcE := fun (p : ℝ × N) (hp : p.1 ∈ Icc s t) (i : Fin 3) =>
    hB.continuousAt_extDeriv hf hO (hstO hp) 0 i.succ
  have hcS := fun (p : ℝ × N) (hp : p.1 ∈ Icc s t) (i : Fin 3) =>
    hB.continuousAt_deriv hO S (hstO hp) i
  have h1 := intervalIntegrable_integral hf hst fun p hp =>
    tendsto_finsetSum Finset.univ fun i _ => (hcS p hp i).inner (hcE p hp i)
  have h2 := intervalIntegrable_integral hf hst fun p hp =>
    tendsto_finsetSum Finset.univ fun i _ => Filter.Tendsto.pow (hcS p hp i).norm 2
  have h3 := intervalIntegrable_integral hf hst fun p hp =>
    tendsto_finsetSum Finset.univ fun i _ => Filter.Tendsto.pow (hcE p hp i).norm 2
  have h4 := sub_le_integral_of_hasDerivAt hst
    (fun r hr => hB.hasDerivAt_secondVariation hO (hstO hr) S ht h0)
    (fun r hr => hB.two_mul_abs_integral_inner_le hO S (hstO hr) hl) (h1.const_mul 2)
    ((h2.const_mul l).add (h3.const_mul l⁻¹)) hr' hr
  rwa [intervalIntegral.integral_add (h2.const_mul l) (h3.const_mul l⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h4

/-- **The integral of the derivative** of the second variation with an increasing weight. -/
theorem neg_integral_mul_le {S : SliceTerm hf q} {C : ℝ} (hS : S.HasGradientBound C) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρm : Monotone ρ) (hρs : ρ s = 0) (hρ1 : ∀ r, 1 ≤ r → ρ r = 1)
    (hs : s ≤ 1 / 2) (ht1 : 1 ≤ t) (hB0 : ∀ i y, B i (t, y) = 0) :
    -∫ r in s..t, ρ r * ∫ y, ∑ i, ⟪S.deriv 0 (fun i y => B i.succ (r, y)) i y,
        extDeriv (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (r, y)⟫ ∂frameVolume f ≤
      (1 + C / 4) * (∫ r in s..1, S.secondVariation fun i y => B i.succ (r, y)) +
        (∫ r in s..1, ∫ y, ∑ i : Fin 3, ‖extDeriv (isLocalFrameOn_cylinderFrame hf) B 0 i.succ
          (r, y)‖ ^ 2 ∂frameVolume f) / 2 := by
  have hcE := fun (p : ℝ × N) (hp : p.1 ∈ Icc s t) (i : Fin 3) =>
    hB.continuousAt_extDeriv hf hO (hstO hp) 0 i.succ
  have hcS := fun (p : ℝ × N) (hp : p.1 ∈ Icc s t) (i : Fin 3) =>
    hB.continuousAt_deriv hO S (hstO hp) i
  refine FurtherProofs.PropertyP.neg_integral_mul_le hs ht1
    (σ := fun r => ∫ y, ∑ i, ‖S.deriv 0 (fun i y => B i.succ (r, y)) i y‖ ^ 2 ∂frameVolume f)
    (fun r hr => hB.hasDerivAt_secondVariation hO (hstO hr) S ht
      (hS.toFun_eq_zero (isConnection_zero _) S.function_zero))
    (fun r hr => hS.integral_inner_deriv_nonneg (isConnection_zero _) S.function_zero
      (hB.isConnection_slice (hstO hr))) ?_ (fun r hr => ?_)
    (fun r hr => hS.integral_sq_deriv_le (isConnection_zero _) S.function_zero
      (hB.isConnection_slice (hstO hr)))
    (intervalIntegrable_integral hf hst fun p hp =>
      tendsto_finsetSum Finset.univ fun i _ => (hcS p hp i).inner (hcE p hp i))
    (intervalIntegrable_integral hf hst fun p hp =>
      tendsto_finsetSum Finset.univ fun i _ => Filter.Tendsto.pow (hcS p hp i).norm 2)
    (intervalIntegrable_integral hf hst fun p hp =>
      tendsto_finsetSum Finset.univ fun i _ => Filter.Tendsto.pow (hcE p hp i).norm 2)
    hρ hρm hρs hρ1
  · simp [SliceTerm.secondVariation, hB0]
  · simpa using hB.two_mul_abs_integral_inner_le hO S (hstO hr) one_pos

end IsConnectionOver

end FurtherProofs.PropertyP
