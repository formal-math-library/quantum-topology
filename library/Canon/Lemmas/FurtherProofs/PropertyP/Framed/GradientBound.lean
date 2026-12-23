/-
Non-negative invariant functions whose values bound their gradients.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceFunction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Functions whose values bound their gradients

The function of a slice term may be non-negative and bound the square of its gradient.  At a zero
its second derivative is then non-negative and bounds the square of the derivative of the gradient.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.HasGradientBound P C`: the condition.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.HasGradientBound.toFun_eq_zero`,
  `FurtherProofs.PropertyP.SliceTerm.HasGradientBound.integral_sq_deriv_le`: the term at a zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [IsManifold I ∞ N] {e : Fin 3 → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

namespace SliceTerm

/-- The function of the term `P` is non-negative, and `C` times its value bounds the square of the
gradient. -/
structure HasGradientBound (P : SliceTerm he q) (C : ℝ) : Prop where
  nonneg {A : Fin 3 → N → ℍ[ℝ]} : IsConnection I q A → 0 ≤ P.function A
  integral_sq_le {A : Fin 3 → N → ℍ[ℝ]} : IsConnection I q A →
    ∫ x, ∑ i, ‖P.toFun A i x‖ ^ 2 ∂frameVolume e ≤ C * P.function A

end SliceTerm

/-- **The second derivative at a minimum** is not negative. -/
theorem nonneg_of_hasDerivAt_of_nonneg {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' c 0) (h0 : f 0 = 0) (h : ∀ t, 0 ≤ f t) : 0 ≤ c := by
  by_contra hc
  have h1 : deriv f = f' := funext fun t => (hf t).deriv
  have hmin : IsLocalMin f 0 := .of_forall fun t => h0.trans_le (h t)
  have hmax : IsLocalMax f 0 := isLocalMax_of_deriv_deriv_neg (by rwa [h1, hf'.deriv, ← not_le])
    hmin.deriv_eq_zero (hf 0).continuousAt
  have h2 : f =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hmax] with t ht using le_antisymm (ht.trans_eq h0) (h t)
  have h3 : f' =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h2.eventuallyEq_nhds] with t ht
    rw [← h1, ht.deriv_eq, deriv_const]
  exact hc (hf'.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h3)).ge

namespace SliceTerm

variable {P Q : SliceTerm he q} {C : ℝ} {A a : Fin 3 → N → ℍ[ℝ]}

/-- The condition depends on the gradient alone. -/
theorem HasGradientBound.congr (h : P.HasGradientBound C) (hPQ : ∀ A, Q.toFun A = P.toFun A) :
    Q.HasGradientBound C := by
  have h1 : Q.function = P.function := funext fun A => by simp only [function, hPQ]
  exact ⟨fun hA => h1 ▸ h.nonneg hA, fun {A} hA => by
    simpa only [hPQ, h1] using h.integral_sq_le hA⟩

/-- Multiples of functions whose values bound their gradients. -/
theorem HasGradientBound.smul (h : P.HasGradientBound C) {c : ℝ} (hc : 0 ≤ c) :
    (c • P).HasGradientBound (c * C) where
  nonneg hA := by
    rw [smul_function]
    exact mul_nonneg hc (h.nonneg hA)
  integral_sq_le {A} hA := by
    simp only [smul_toFun, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, smul_function,
      integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.integral_sq_le hA) (sq_nonneg _)).trans_eq ?_
    rw [Real.norm_of_nonneg hc]
    ring

variable (P) in
/-- The derivative of the gradient along a straight line. -/
theorem deriv_toFun_line (hA : IsConnection I q A) (ha : IsConnection I q a) (t : ℝ) (i : Fin 3)
    (x : N) : _root_.deriv (fun s : ℝ => P.toFun (A + s • a) i x) t =
      P.deriv (A + t • a) a i x := by
  refine (P.hasDerivAt t i x (hA.line ha)).deriv.trans ?_
  congr
  funext j y
  simpa using (((hasDerivAt_id' t).smul_const (a j y)).const_add (A j y)).deriv

variable [CompactSpace N]

variable (P) in
/-- The derivative of the function along a straight line. -/
theorem hasDerivAt_function_line (hA : IsConnection I q A) (ha : IsConnection I q a) (t : ℝ) :
    HasDerivAt (fun t : ℝ => P.function (A + t • a))
      (∫ x, ∑ i, ⟪P.toFun (A + t • a) i x, a i x⟫ ∂frameVolume e) t := by
  have h : ∀ i x, _root_.deriv (fun s : ℝ => (A + s • a) i x) t = a i x := fun i x => by
    simpa using (((hasDerivAt_id' t).smul_const (a i x)).const_add (A i x)).deriv
  simpa only [h] using P.hasDerivAt_function (hA.line ha) t

variable (P) in
/-- The second derivative of the function along a straight line. -/
theorem hasDerivAt_integral_inner_line (hA : IsConnection I q A) (ha : IsConnection I q a) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, ∑ i, ⟪P.toFun (A + t • a) i x, a i x⟫ ∂frameVolume e)
      (∫ x, ∑ i, ⟪P.deriv (A + t • a) a i x, a i x⟫ ∂frameVolume e) t := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  simpa [P.deriv_toFun_line hA ha] using (P.isConnectionPath (hA.line ha)).hasDerivAt_integral_inner
    (μ := frameVolume e) ha.path t

/-- **The second derivative at a zero** of a non-negative function. -/
theorem HasGradientBound.integral_inner_deriv_nonneg (h : P.HasGradientBound C)
    (hA : IsConnection I q A) (h0 : P.function A = 0) (ha : IsConnection I q a) :
    0 ≤ ∫ x, ∑ i, ⟪P.deriv A a i x, a i x⟫ ∂frameVolume e := by
  have h1 := P.hasDerivAt_integral_inner_line hA ha 0
  rw [zero_smul, add_zero] at h1
  exact nonneg_of_hasDerivAt_of_nonneg (P.hasDerivAt_function_line hA ha) h1 (by simpa using h0)
    fun t => h.nonneg ((hA.line ha).isConnection t)

omit P in
/-- **Sums of functions** whose values bound their gradients. -/
theorem HasGradientBound.sum {κ : Type*} (s : Finset κ) {P : κ → SliceTerm he q}
    (h : ∀ k ∈ s, (P k).HasGradientBound C) : (sum s P).HasGradientBound (s.card * C) where
  nonneg hA := by
    rw [sum_function s P hA]
    exact Finset.sum_nonneg fun k hk => (h k hk).nonneg hA
  integral_sq_le {A} hA := by
    have := isLocallyFiniteMeasure_frameVolume he
    have hi : ∀ P : SliceTerm he q, Integrable (fun x => ∑ i, ‖P.toFun A i x‖ ^ 2)
        (frameVolume e) := fun P => (continuous_finsetSum _ fun i _ => (SliceTerm.isConnection
          (P := P) hA i).1.continuous.norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    calc ∫ x, ∑ i, ‖(SliceTerm.sum s P).toFun A i x‖ ^ 2 ∂frameVolume e
        ≤ ∫ x, s.card * ∑ k ∈ s, ∑ i, ‖(P k).toFun A i x‖ ^ 2 ∂frameVolume e := by
          refine integral_mono (hi _) ((integrable_finsetSum s fun k _ => hi (P k)).const_mul _)
            fun x => ?_
          beta_reduce
          rw [Finset.sum_comm, Finset.mul_sum, SliceTerm.sum_toFun]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_apply, Finset.sum_apply]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
            sq_sum_le_card_mul_sum_sq
      _ = s.card * ∑ k ∈ s, ∫ x, ∑ i, ‖(P k).toFun A i x‖ ^ 2 ∂frameVolume e := by
          rw [integral_const_mul, integral_finsetSum s fun k _ => hi (P k)]
      _ ≤ s.card * ∑ k ∈ s, C * (P k).function A :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => (h k hk).integral_sq_le hA)
            (Nat.cast_nonneg _)
      _ = s.card * C * (SliceTerm.sum s P).function A := by
          rw [sum_function s P hA, ← Finset.mul_sum, mul_assoc]

variable [BoundarylessManifold I N]

/-- **The gradient at a zero** of a non-negative function. -/
theorem HasGradientBound.toFun_eq_zero (h : P.HasGradientBound C) (hA : IsConnection I q A)
    (h0 : P.function A = 0) : P.toFun A = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hP := SliceTerm.isConnection (P := P) hA
  have hc : Continuous fun x => ∑ i, ‖P.toFun A i x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (hP i).1.continuous.norm.pow 2
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1
      (le_antisymm ((h.integral_sq_le hA).trans_eq (by rw [h0, mul_zero]))
        (integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _))
  have h2 := (hc.ae_eq_iff_eq _ continuous_const).1 h1
  funext i x
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖P.toFun A i x‖).1
    (congrFun h2 x) i (Finset.mem_univ i)
  simpa using h3

/-- **The derivative of the gradient at a zero** is bounded by the second derivative. -/
theorem HasGradientBound.integral_sq_deriv_le (h : P.HasGradientBound C) (hA : IsConnection I q A)
    (h0 : P.function A = 0) (ha : IsConnection I q a) :
    2 * ∫ x, ∑ i, ‖P.deriv A a i x‖ ^ 2 ∂frameVolume e ≤
      C * ∫ x, ∑ i, ⟪P.deriv A a i x, a i x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hp := P.isConnectionPath (hA.line ha)
  have hd := P.isConnectionPath_deriv (hA.line ha) ha.path
  have h1 := hp.hasDerivAt_integral_inner (μ := frameVolume e) hp
  have h2 := hp.hasDerivAt_integral_inner (μ := frameVolume e) hd 0
  simp only [P.deriv_toFun_line hA ha] at h1 h2
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => C * P.function (A + t • a) -
      ∫ x, ∑ i, ⟪P.toFun (A + t • a) i x, P.toFun (A + t • a) i x⟫ ∂frameVolume e)
      (C * (∫ x, ∑ i, ⟪P.toFun (A + t • a) i x, a i x⟫ ∂frameVolume e) -
        2 * ∫ x, ∑ i, ⟪P.toFun (A + t • a) i x, P.deriv (A + t • a) a i x⟫ ∂frameVolume e) t :=
    fun t => by
      refine (((P.hasDerivAt_function_line hA ha t).const_mul C).sub (h1 t)).congr_deriv ?_
      simp only [real_inner_comm (P.toFun _ _ _) (P.deriv _ _ _ _), two_mul]
  have h4 := ((P.hasDerivAt_integral_inner_line hA ha 0).const_mul C).sub (h2.const_mul 2)
  have h5 := nonneg_of_hasDerivAt_of_nonneg h3 h4
    (by simp [h0, h.toFun_eq_zero hA h0]) fun t => sub_nonneg.2 (by
      simpa only [real_inner_self_eq_norm_sq] using h.integral_sq_le ((hA.line ha).isConnection t))
  simpa [h.toFun_eq_zero hA h0] using h5

end SliceTerm

end FurtherProofs.PropertyP
