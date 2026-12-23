/-
The multiplier of the linearised equation of critical points at a flat connection.
-/
import Canon.Lemmas.InstantonFloer.ClosedConnection
import Canon.Lemmas.InstantonFloer.ClosedConnection.Core
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm

/-!
# Multipliers at flat connections

The linearised equation of critical points on a closed three-manifold with gauge fixing has a
multiplier, the function `f` with `*d_A a + P'(A) a = d_A f`.  If the connection `A` is flat and the
term `P` vanishes at `A`, then `f` is parallel.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.deriv_covDeriv`: the derivative of a slice term along gauge
  orbits.
* `FurtherProofs.PropertyP.SliceTerm.covDeriv_eq_zero`: multipliers are parallel.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} (P : SliceTerm he q)
  {A a : Fin 3 → N → ℍ[ℝ]} {f : N → ℍ[ℝ]}

omit [BoundarylessManifold I N] [T2Space N] [CompactSpace N] in
/-- The derivative of a slice term along a line. -/
theorem hasDerivAt_line (hA : IsConnection I q A) (ha : IsConnection I q a) (i : Fin 3) (x : N) :
    HasDerivAt (fun s : ℝ => P.toFun (A + s • a) i x) (P.deriv A a i x) 0 := by
  have h := P.hasDerivAt 0 i x (hA.line ha)
  have h0 : (fun j y => _root_.deriv (fun s : ℝ => (A + s • a) j y) 0) = a := funext fun j =>
    funext fun y => ((((hasDerivAt_id (0 : ℝ)).smul_const (a j y)).const_add (A j y)).deriv).trans
      (one_smul ℝ _)
  rwa [h0, zero_smul, add_zero] at h

/-- **A slice term varies by brackets along gauge orbits.** -/
theorem deriv_covDeriv (ht : IsTwist e q) (hA : IsConnection I q A)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hre : ∀ x, (f x).re = 0) (hft : IsTwisted q f) (i : Fin 3)
    (x : N) : P.deriv A (covDeriv e A f) i x = ⁅P.toFun A i x, f x⁆ := by
  have := isOpenPosMeasure_frameVolume he
  set a := covDeriv e A f with ha'
  have ha : IsConnection I q a := hA.covDeriv ht he hf hre hft
  have hP := (isConnection (P := P) hA i).1.continuous
  have hc : Continuous fun x => ⁅P.toFun A i x, f x⁆ :=
    (hP.mul hf.continuous).sub (hf.continuous.mul hP)
  refine congrFun ((Continuous.ae_eq_iff_eq (frameVolume e)
    (isConnection_deriv (P := P) hA ha i).1.continuous hc).1 ?_) x
  have hfa : Continuous fun x => formSize (fun j y => f y * a j y) x :=
    continuous_finsetSum _ fun j _ => (hf.continuous.mul (ha j).1.continuous).enorm
  obtain ⟨C, hC⟩ := exists_formSize_le (a := fun j y => f y * a j y)
    (fun j => hf.continuous.mul (ha j).1.continuous) isCompact_univ
    fun x hx => absurd (mem_univ x) hx
  filter_upwards [P.majorant.ae_ne_top hfa.measurable hC] with x hx
  set K := (P.majorant.toFun (formSize fun j y => f y * a j y) x).toReal
  let F : ℝ → ℍ[ℝ] := fun s => (1 + s • f x) * P.toFun (A + s • a) i x -
    P.toFun A i x * (1 + s • f x)
  have hF : ∀ s, ‖F s‖ ≤ K * ‖s - 0‖ ^ 2 := fun s => by
    have h1 := P.formSize_mul_sub_le (f := fun y => 1 + s • f y) x hA ((hA.line ha).isConnection s)
      (contMDiff_const.add ((contDiff_const_smul s).comp_contMDiff hf)) fun g y => by
        show 1 + s • f (g • y) = q g * (1 + s • f y) * (q g)⁻¹
        rw [hft, mul_add, add_mul, mul_one, mul_inv_cancel₀ (ht.ne_zero g), mul_smul_comm,
          smul_mul_assoc]
    rw [frameDeriv_one_add_smul_add (hf.mdifferentiable (by simp)),
      funext (formSize_smul _ _)] at h1
    have h2 := (Finset.single_le_sum (f := fun i => ‖(1 + s • f x) * P.toFun (A + s • a) i x -
      P.toFun A i x * (1 + s • f x)‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
        (h1.trans_eq (congrFun (P.majorant.smul ‖-s ^ 2‖₊ hfa.measurable) x))
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hx) h2
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, norm_neg, norm_pow] at h3
    rw [sub_zero, mul_comm]
    exact h3
  have h1 : HasDerivAt (fun s : ℝ => 1 + s • f x) (f x) 0 :=
    (((hasDerivAt_id 0).smul_const (f x)).const_add 1).congr_deriv (one_smul ℝ _)
  have h2 := (h1.mul (P.hasDerivAt_line hA ha i x)).sub (h1.const_mul (P.toFun A i x))
  have h3 : F =O[𝓝 0] fun s => ‖s - 0‖ ^ 2 := .of_bound K (Eventually.of_forall fun s => by
    rw [norm_pow, norm_norm]
    exact hF s)
  have h4 := h2.unique (h3.hasFDerivAt one_lt_two).hasDerivAt
  simp only [zero_smul, add_zero, one_mul, zero_apply] at h4
  rw [Ring.lie_def, ← sub_eq_zero, ← h4]
  abel

end Orbit

section Multiplier

open InstantonFloer.Closed hiding IsConnection covDeriv gaugeGroup gaugeTransform

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {P : SliceTerm e.isFrame q} {A a : Form N}
  {f : N → ℍ[ℝ]}

/-- **Multipliers are parallel** at flat connections. -/
theorem covDeriv_eq_zero (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A)
    (hflat : ∀ x i, starCurvature e A i x = 0) (hP : ∀ i x, P.toFun A i x = 0)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hre : ∀ x, (f x).re = 0) (hft : IsTwisted q f)
    (ha : IsConnection (𝓡 3) q a) (h : ∀ i x, covExtDeriv e.isFrame A a (i + 1) (i + 2) x +
      P.deriv A a i x = covDeriv e.toFun A f i x) (i : Fin 3) (x : N) :
    covDeriv e.toFun A f i x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have := isOpenPosMeasure_frameVolume e.isFrame
  set b : Form N := covDeriv e.toFun A f with hb'
  have hb : IsConnection (𝓡 3) q b := hA.covDeriv ht e.isFrame hf hre hft
  have hint : ∀ {h : N → ℝ}, Continuous h → Integrable h (frameVolume e.toFun) := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH : ∀ (a : Form N) (i : Fin 3) (x : N), (extendedHessian e A (0, a)).2 i x =
      covExtDeriv e.isFrame A a (i + 1) (i + 2) x := fun a i x => by
    have h1 : e.deriv i (0 : N → ℍ[ℝ]) x = 0 := frameDeriv_fun_const e.toFun i 0 x
    have h2 : (extendedHessian e A (0, a)).2 i x = e.deriv i (0 : N → ℍ[ℝ]) x + ⁅A i x, 0⁆ +
      covExtDeriv e.isFrame A a (i + 1) (i + 2) x := by
        simp only [extendedHessian, covExtDeriv, extDeriv, starCovCurl]
        rfl
    rw [h2, h1, Ring.lie_def, mul_zero, zero_mul, sub_zero, zero_add, zero_add]
  have hb0 : ∀ i x, covExtDeriv e.isFrame A b (i + 1) (i + 2) x = 0 := fun i x => by
    rw [hb', covExtDeriv_covDeriv e.isFrame (fun i => (hA i).1) hf,
      show curvature e.isFrame A (i + 1) (i + 2) x = 0 from hflat x i, Ring.lie_def, zero_mul,
      mul_zero, sub_zero]
  have h1 : ∫ x, ∑ i, ⟪covExtDeriv e.isFrame A a (i + 1) (i + 2) x, b i x⟫ ∂frameVolume e.toFun =
      0 := by
    have h2 := integral_inner_extendedHessian e A (fun i => ⟨(hA i).1, (hA i).2.1⟩) (0, a) (0, b)
      contMDiff_const (fun i => (ha i).1) contMDiff_const fun i => (hb i).1
    simp only [pairInner, hH, hb0, Pi.zero_apply, inner_zero_left, inner_zero_right, zero_add,
      Finset.sum_const_zero, integral_zero] at h2
    exact h2
  have h2 : ∫ x, ∑ i, ⟪P.deriv A a i x, b i x⟫ ∂frameVolume e.toFun = 0 := by
    rw [P.integral_inner_deriv hA ha hb]
    simp only [hb', P.deriv_covDeriv ht hA hf hre hft, hP, Ring.lie_def, zero_mul, mul_zero,
      sub_zero, inner_zero_right, Finset.sum_const_zero, integral_zero]
  have hPc : ∀ i, Continuous (P.deriv A a i) := fun i =>
    (isConnection_deriv (P := P) hA ha i).1.continuous
  have hbc : ∀ i, Continuous (b i) := fun i => (hb i).1.continuous
  have hac : ∀ i, Continuous (covExtDeriv e.isFrame A a (i + 1) (i + 2)) := fun i => by
    have h3 : covExtDeriv e.isFrame A a (i + 1) (i + 2) = fun x => b i x - P.deriv A a i x :=
      funext fun x => eq_sub_of_add_eq (h i x)
    rw [h3]
    exact (hbc i).sub (hPc i)
  have h3 : ∫ x, ∑ i, ‖b i x‖ ^ 2 ∂frameVolume e.toFun = 0 := by
    have h4 : ∀ x, ∑ i, ‖b i x‖ ^ 2 = ∑ i, ⟪covExtDeriv e.isFrame A a (i + 1) (i + 2) x, b i x⟫ +
        ∑ i, ⟪P.deriv A a i x, b i x⟫ := fun x => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← inner_add_left, h, real_inner_self_eq_norm_sq]
    simp_rw [h4]
    rw [integral_add (hint (continuous_finsetSum _ fun i _ => (hac i).inner (hbc i)))
      (hint (continuous_finsetSum _ fun i _ => (hPc i).inner (hbc i))), h1, h2, add_zero]
  have hc : Continuous fun x => ∑ i, ‖b i x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (hbc i).norm.pow 2
  have h4 := (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (hint hc)).1 h3
  have h5 := congrFun ((hc.ae_eq_iff_eq (frameVolume e.toFun) continuous_zero).1 h4) x
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h5 i (Finset.mem_univ i)))

end Multiplier

end FurtherProofs.PropertyP.SliceTerm
