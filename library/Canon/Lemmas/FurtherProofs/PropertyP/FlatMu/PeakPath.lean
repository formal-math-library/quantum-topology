/-
The distance from the maximum of a function along a path of connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFunction

/-!
# The distance from the maximum along a path

If the gradient of a function is small against the distance from the maximum, the distance at
one time and the energy in between bound the distance at a nearby time.

## Main results

* `FurtherProofs.PropertyP.le_of_abs_deriv_le`: a differential inequality.
* `FurtherProofs.PropertyP.IsConnectionOver.function_sub_le`: the distance from the maximum.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

private theorem le_aux {φ φ' μ : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ0 : 0 ≤ φ 0) (hμ : Continuous μ) (hμ0 : ∀ t, 0 ≤ μ t)
    (h : ∀ t, φ' t ≤ (φ t + δ * μ t) / 10) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 5) :
    φ t ≤ 2 * φ 0 + δ * ∫ s in (0 : ℝ)..t, μ s := by
  have h1 : AntitoneOn (fun s => φ s * Real.exp (-s / 10) - δ / 2 * ∫ r in (0 : ℝ)..s, μ r)
      (Ici 0) := by
    have h2 : ∀ s, HasDerivAt (fun s => φ s * Real.exp (-s / 10) -
        δ / 2 * ∫ r in (0 : ℝ)..s, μ r) ((φ' s - φ s / 10) * Real.exp (-s / 10) - δ / 2 * μ s) s :=
      fun s => (((hφ s).mul ((hasDerivAt_neg s).div_const 10).exp).sub
        ((hμ.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _)).congr_deriv (by ring)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (h2 s).continuousAt.continuousWithinAt)
      (fun s _ => (h2 s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(h2 s).deriv, sub_nonpos]
    have h3 : Real.exp (-s / 10) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mem_Ioi.1 hs])
    calc _ ≤ δ / 2 * μ s * Real.exp (-s / 10) := by
          gcongr
          linarith [h s, mul_nonneg hδ (hμ0 s)]
      _ ≤ _ := mul_le_of_le_one_right (by have := hμ0 s; positivity) h3
  have h2 := h1 self_mem_Ici ht0 ht0
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, intervalIntegral.integral_same, mul_zero,
    sub_zero] at h2
  have h3 : 0 ≤ ∫ r in (0 : ℝ)..t, μ r := intervalIntegral.integral_nonneg ht0 fun s _ => hμ0 s
  have h4 : φ t = φ t * Real.exp (-t / 10) * Real.exp (t / 10) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  have h5 : Real.exp (t / 10) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [h4]
  calc _ ≤ (φ 0 + δ / 2 * ∫ r in (0 : ℝ)..t, μ r) * Real.exp (t / 10) := by
        gcongr
        linarith
    _ ≤ (φ 0 + δ / 2 * ∫ r in (0 : ℝ)..t, μ r) * 2 := by gcongr
    _ = _ := by ring

/-- **A differential inequality.** -/
theorem le_of_abs_deriv_le {φ φ' μ : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ0 : 0 ≤ φ 0) (hμ : Continuous μ) (hμ0 : ∀ t, 0 ≤ μ t)
    (h : ∀ t, |φ' t| ≤ (φ t + δ * μ t) / 10) {t : ℝ} (ht : t ∈ Icc (-5) 5) :
    φ t ≤ 2 * φ 0 + δ * ∫ s in (-5)..5, μ s := by
  have hi : ∀ a b, IntervalIntegrable μ volume a b := hμ.intervalIntegrable
  rcases le_total 0 t with h0 | h0
  · refine (le_aux hδ hφ hφ0 hμ hμ0 (fun s => (le_abs_self _).trans (h s)) h0 ht.2).trans ?_
    gcongr
    exact intervalIntegral.integral_mono_interval (by norm_num) h0 ht.2 (.of_forall hμ0) (hi _ _)
  · have h1 := le_aux (φ := fun s => φ (-s)) (φ' := fun s => -φ' (-s)) (μ := fun s => μ (-s)) hδ
      (fun s => ((hφ (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)) (by simpa)
      (hμ.comp continuous_neg) (fun s => hμ0 _) (fun s => (neg_le_abs _).trans (h (-s)))
      (t := -t) (by linarith) (by linarith [ht.1])
    simp only [neg_neg, neg_zero] at h1
    refine h1.trans ?_
    rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero]
    gcongr
    exact intervalIntegral.integral_mono_interval ht.1 h0 (by norm_num) (.of_forall hμ0) (hi _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {S : SliceTerm hf q} {B : Fin 3 → N → ℍ[ℝ]} {C : Fin 4 → ℝ × N → ℍ[ℝ]} {δ : ℝ}

omit [BoundarylessManifold J N] [T2Space N] in
/-- The square of the mixed part of the curvature is continuous in the time. -/
theorem IsConnectionOver.continuous_integral_mixed (hC : IsConnectionOver J q univ C)
    (hf : IsLocalFrameOn J E ∞ f univ) : Continuous fun t => ∫ y, ∑ i : Fin 3,
      ‖curvature (isLocalFrameOn_cylinderFrame hf) C 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have h1 := continuous_parametric_integral_of_continuous (μ := frameVolume f)
    (f := fun t y => ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) C 0 i.succ
      (t, y)‖ ^ 2) (continuous_finsetSum _ fun i _ => (continuous_iff_continuousAt.2 fun p =>
        hC.continuousAt_curvature hf isOpen_univ (mem_univ _) 0 _).norm.pow 2) isCompact_univ
  rwa [Measure.restrict_univ] at h1

/-- **The distance from the maximum** at the times between `-5` and `5`. -/
theorem IsConnectionOver.function_sub_le (hC : IsConnectionOver J q univ C) (hS : S.IsPeak B δ)
    (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc (-5) 5) :
    S.function B - S.function (fun i y => C i.succ (t, y)) ≤
      2 * (S.function B - S.function fun i y => C i.succ (0, y)) +
        25 * δ * ∫ t in (-5)..5, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) C 0
          i.succ (t, y)‖ ^ 2 ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hC' := (hC.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  refine le_of_abs_deriv_le (by positivity) (fun t => (hC.hasDerivAt_function S isOpen_univ
    (mem_univ t)).const_sub _) (sub_nonneg.2 (hS.function_le (hC' 0)))
      (hC.continuous_integral_mixed hf) (fun t => integral_nonneg fun y =>
        Finset.sum_nonneg fun i _ => by positivity) (fun t => ?_) ht
  have h1 : Integrable (fun y => ∑ i, ‖S.toFun (fun i y => C i.succ (t, y)) i y‖ ^ 2)
      (frameVolume f) := (continuous_finsetSum _ fun i _ => (SliceTerm.isConnection (P := S)
    (hC' t) i).1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun y => ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf) C 0
      i.succ (t, y)‖ ^ 2) (frameVolume f) := (continuous_finsetSum _ fun i _ =>
    (hC.continuous_curvature_zero_succ hf isOpen_univ (mem_univ t)
      i).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [abs_neg, ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le (((h1.const_mul δ⁻¹).add
    (h2.const_mul (25 * δ))).div_const 10) (.of_forall fun y => ?_)).trans ?_
  · rw [Pi.add_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    set a := ‖S.toFun (fun i y => C i.succ (t, y)) i y‖
    set b := ‖curvature (isLocalFrameOn_cylinderFrame hf) C 0 i.succ (t, y)‖
    have h3 : 0 ≤ δ⁻¹ * (a - 5 * δ * b) ^ 2 := by positivity
    have h4 : δ⁻¹ * (a - 5 * δ * b) ^ 2 = δ⁻¹ * a ^ 2 + 25 * δ * b ^ 2 - 10 * (a * b) := by
      field_simp
      ring
    linarith
  · rw [integral_div, integral_add' (h1.const_mul _) (h2.const_mul _), integral_const_mul,
      integral_const_mul]
    have h3 := mul_le_mul_of_nonneg_left (hS.integral_sq_le (hC' t)) (inv_nonneg.2 hδ.le)
    rw [inv_mul_cancel_left₀ hδ.ne'] at h3
    gcongr
    exact h3

end FurtherProofs.PropertyP
