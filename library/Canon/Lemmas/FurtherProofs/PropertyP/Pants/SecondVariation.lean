/-
The second variation of the function of a slice term along the slices of a one-form.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CylinderForm
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Multiplier
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GradientBound

/-!
# The second variation along the slices

Let `S` be the gradient of an invariant function of the connections on a closed three-manifold which
vanishes at the trivial connection `0`.  The second variation of the function at `0` is a quadratic
form, whose derivative along the slices of a one-form on a cylinder only depends on the mixed part
of the exterior derivative.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.secondVariation S a`: the second variation at `0`.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.hasDerivAt_secondVariation`: its derivative along the
  slices.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.InstantonKnot (exists_contDiff_eventuallyEq_id)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth function with values in an open set of times which is the time near one of them. -/
private theorem exists_contDiff_eventuallyEq_id {S : Set ℝ} (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, φ s ∈ S) ∧ φ =ᶠ[𝓝 t] id := by
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS t ht
  let χ : ContDiffBump t := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun s => t + χ s * (s - t), contDiff_const.add (χ.contDiff.mul (by fun_prop)),
    fun s => hεS ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
    rcases lt_or_ge (dist s t) (ε / 2) with h | h
    · rw [Real.dist_eq] at h
      nlinarith [χ.le_one (x := s), abs_nonneg (s - t), χ.nonneg (x := s)]
    · rw [χ.zero_of_le_dist h, zero_mul]
      exact hε
  · filter_upwards [χ.eventuallyEq_one] with s hs
    rw [hs, Pi.one_apply, one_mul, add_sub_cancel, id]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}

/-- The second variation at the connection `0` of the function with the gradient `S`. -/
def SliceTerm.secondVariation (S : SliceTerm hf q) (a : Fin 3 → N → ℍ[ℝ]) : ℝ :=
  ∫ y, ∑ i, ⟪S.deriv 0 a i y, a i y⟫ ∂frameVolume f

variable [CompactSpace N]

/-- The derivative of the second variation along a path. -/
theorem SliceTerm.hasDerivAt_secondVariation (S : SliceTerm hf q) {a : ℝ → Fin 3 → N → ℍ[ℝ]}
    (ha : IsConnectionPath J q a) (t : ℝ) :
    HasDerivAt (fun s => S.secondVariation (a s))
      (2 * ∫ y, ∑ i, ⟪S.deriv 0 (a t) i y, _root_.deriv (fun s => a s i y) t⟫ ∂frameVolume f)
      t := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have : IsFiniteMeasure (frameVolume f) := CompactSpace.isFiniteMeasure
  have h0 : IsConnectionPath J q fun s => S.deriv 0 (a s) :=
    S.isConnectionPath_deriv (isConnection_zero _).path ha
  have h1 := h0.hasDerivAt_integral_inner (μ := frameVolume f) ha t
  have h2 := h0.hasDerivAt_integral_inner (μ := frameVolume f) (ha.isConnection t).path t
  have h3 := (h0.isConnection t).path.hasDerivAt_integral_inner (μ := frameVolume f) ha t
  have h4 : (fun s => ∫ y, ∑ i, ⟪S.deriv 0 (a s) i y, a t i y⟫ ∂frameVolume f) =
      fun s => ∫ y, ∑ i, ⟪S.deriv 0 (a t) i y, a s i y⟫ ∂frameVolume f := funext fun s => by
    rw [S.integral_inner_deriv (isConnection_zero _) (ha.isConnection s) (ha.isConnection t)]
    simp only [real_inner_comm]
  rw [h4] at h2
  have h5 := h2.unique h3
  simp only [deriv_const, inner_zero_right, inner_zero_left, Finset.sum_const_zero, integral_zero,
    add_zero, zero_add] at h5
  refine h1.congr_deriv ?_
  rw [h5, two_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] in
/-- The slices of a connection on a cylinder. -/
theorem IsConnectionOver.isConnection_slice {O : Set ℝ} {B : Fin 4 → ℝ × N → ℍ[ℝ]}
    (hB : IsConnectionOver J q O B) {t : ℝ} (ht : t ∈ O) :
    IsConnection J q fun (i : Fin 3) y => B i.succ (t, y) := fun i =>
  ⟨fun y => (hB.contMDiffAt i.succ (t, y) ht).comp y
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt, fun y => hB.re_eq_zero i.succ (t, y) ht,
    fun g y => hB.smul i.succ g t y ht⟩

omit [CompactSpace N] in
/-- The derivative of a slice term along the slices of a form on a cylinder is continuous. -/
theorem IsConnectionOver.continuousAt_deriv {O : Set ℝ} {B : Fin 4 → ℝ × N → ℍ[ℝ]}
    (hB : IsConnectionOver J q O B) (hO : IsOpen O) (S : SliceTerm hf q) {p : ℝ × N} (hp : p.1 ∈ O)
    (i : Fin 3) :
    ContinuousAt (fun p : ℝ × N => S.deriv 0 (fun i y => B i.succ (p.1, y)) i p.2) p := by
  obtain ⟨φ, hφ, hφS, hφt⟩ := exists_contDiff_eventuallyEq_id hO hp
  have h1 := ((S.isConnectionPath_deriv (isConnection_zero _).path
    (hB.isConnectionPath hφ hφS)).contMDiff i).continuous.continuousAt (x := p)
  refine h1.congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually hφt] with z hz
  rw [hz, id]

variable (hf) in
omit [CompactSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- The exterior derivative of a form on a cylinder is continuous. -/
theorem IsConnectionOver.continuousAt_extDeriv {O : Set ℝ} {B : Fin 4 → ℝ × N → ℍ[ℝ]}
    (hB : IsConnectionOver J q O B) (hO : IsOpen O) {p : ℝ × N} (hp : p.1 ∈ O) (i k : Fin 4) :
    ContinuousAt (extDeriv (isLocalFrameOn_cylinderFrame hf) B i k) p := by
  have h := fun i => (hB.contMDiffAt i p hp).continuousAt
  refine ((hB.continuousAt_curvature hf hO hp i k).sub (((h i).mul (h k)).sub
    ((h k).mul (h i)))).congr (.of_forall fun z => ?_)
  simp [curvature, Ring.lie_def]

variable [BoundarylessManifold J N] [T2Space N]

omit [T2Space N] in
/-- The derivative of a slice term at `0` in the mean, if its function is not negative. -/
theorem SliceTerm.HasGradientBound.integral_sq_deriv_zero_le {S : SliceTerm hf q} {C : ℝ}
    (h : S.HasGradientBound C) {a : Fin 3 → N → ℍ[ℝ]} (ha : IsConnection J q a) :
    ∫ y, ∑ i, ‖S.deriv 0 a i y‖ ^ 2 ∂frameVolume f ≤
      C ^ 2 / 4 * ∫ y, ∑ i, ‖a i y‖ ^ 2 ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hi : ∀ {F : N → ℝ}, Continuous F → Integrable F (frameVolume f) := fun hF =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : ∀ i, Continuous (S.deriv 0 a i) := fun i =>
    (S.isConnection_deriv (isConnection_zero _) ha i).1.continuous
  have hac : ∀ i, Continuous (a i) := fun i => (ha i).1.continuous
  have hs : Continuous fun y => ∑ i, ‖S.deriv 0 a i y‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (hd i).norm.pow 2
  have hs' : Continuous fun y => C ^ 2 / 4 * ∑ i, ‖a i y‖ ^ 2 :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (hac i).norm.pow 2)
  have h1 := h.integral_sq_deriv_le (isConnection_zero _) S.function_zero ha
  have h2 : C * ∫ y, ∑ i, ⟪S.deriv 0 a i y, a i y⟫ ∂frameVolume f ≤
      (∫ y, ∑ i, ‖S.deriv 0 a i y‖ ^ 2 ∂frameVolume f) +
        C ^ 2 / 4 * ∫ y, ∑ i, ‖a i y‖ ^ 2 ∂frameVolume f := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi hs) (hi hs')]
    refine integral_mono (hi (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (hd i).inner (hac i)))) (hi (hs.add hs')) fun y => ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h4 := norm_sub_sq_real (S.deriv 0 a i y) ((C / 2) • a i y)
    rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h4
    nlinarith [sq_nonneg ‖S.deriv 0 a i y - (C / 2) • a i y‖]
  linarith

/-- The derivative of a slice term at `0` is orthogonal to the derivatives of functions, if the term
vanishes there. -/
theorem SliceTerm.integral_inner_deriv_frameDeriv (S : SliceTerm hf q) (ht : IsTwist f q)
    (h0 : S.toFun 0 = 0) {a : Fin 3 → N → ℍ[ℝ]} (ha : IsConnection J q a) {b : N → ℍ[ℝ]}
    (hb : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ b) (hre : ∀ y, (b y).re = 0) (hbt : IsTwisted q b) :
    ∫ y, ∑ i, ⟪S.deriv 0 a i y, frameDeriv f i b y⟫ ∂frameVolume f = 0 := by
  have h1 : covDeriv f 0 b = fun i => frameDeriv f i b := funext fun i => funext fun y => by
    simp [covDeriv, Ring.lie_def]
  have h2 := S.integral_inner_deriv (isConnection_zero _) ha
    ((isConnection_zero _).covDeriv ht hf hb hre hbt)
  rw [h1] at h2
  refine h2.trans ?_
  rw [← h1]
  simp [S.deriv_covDeriv ht (isConnection_zero _) hb hre hbt, h0, Ring.lie_def]

variable {B : Fin 4 → ℝ × N → ℍ[ℝ]} {O : Set ℝ}

namespace IsConnectionOver

variable (hB : IsConnectionOver J q O B) (hO : IsOpen O) {t : ℝ} (ht : t ∈ O)
include hB hO ht

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- The mixed part of the exterior derivative on a cylinder. -/
theorem extDeriv_zero_succ (i : Fin 3) (y : N) :
    extDeriv (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y) =
      deriv (fun s => B i.succ (s, y)) t - frameDeriv f i (fun y => B 0 (t, y)) y := by
  have h1 := hB.curvature_zero_succ hf hO ht i y
  rw [curvature, covDeriv, Ring.lie_def, Ring.lie_def, ← eq_sub_iff_add_eq] at h1
  rw [h1]
  abel

/-- **The derivative of the second variation** along the slices of a one-form. -/
theorem hasDerivAt_secondVariation (S : SliceTerm hf q) (htw : IsTwist f q) (h0 : S.toFun 0 = 0) :
    HasDerivAt (fun s => S.secondVariation fun i y => B i.succ (s, y))
      (2 * ∫ y, ∑ i, ⟪S.deriv 0 (fun i y => B i.succ (t, y)) i y,
        extDeriv (isLocalFrameOn_cylinderFrame hf) B 0 i.succ (t, y)⟫ ∂frameVolume f) t := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨φ, hφ, hφS, hφt⟩ := exists_contDiff_eventuallyEq_id hO ht
  have hp := hB.isConnectionPath hφ hφS
  have h4 : φ t = t := hφt.eq_of_nhds
  have hs : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => B 0 (t, y) := fun y =>
    (hB.contMDiffAt 0 (t, y) ht).comp y (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have ha := hB.isConnection_slice ht
  have h5 : ∀ (i : Fin 3) y,
      deriv (fun s => B i.succ (φ s, y)) t = deriv (fun s => B i.succ (s, y)) t := fun i y => by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hφt] with s hs
      rw [hs, id]
  refine ((S.hasDerivAt_secondVariation hp t).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hφt] with s hs
    rw [hs, id]
  · simp only [h4, h5, hB.extDeriv_zero_succ (hf := hf) hO ht, inner_sub_right,
      Finset.sum_sub_distrib]
    rw [integral_sub, S.integral_inner_deriv_frameDeriv htw h0 ha hs (fun y => hB.re_eq_zero 0 _ ht)
      (fun g y => hB.smul 0 g t y ht), sub_zero]
    · have h := hp.velocity.isConnection t
      simp only [h5] at h
      exact (continuous_finsetSum _ fun i _ => (S.isConnection_deriv (isConnection_zero _)
        ha i).1.continuous.inner (h i).1.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · exact (continuous_finsetSum _ fun i _ => (S.isConnection_deriv (isConnection_zero _)
        ha i).1.continuous.inner (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf i)
          hs).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end IsConnectionOver

end FurtherProofs.PropertyP
