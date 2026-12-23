/-
The formula of Weitzenböck and Gårding's inequality for operators of Dirac type over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weitzenbock
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Green

/-!
# The formula of Weitzenböck over orbifolds

For a parallel symbol `γ` of Dirac type the operator `D u = ∑ i, γ i (∇ i u)` satisfies
`‖D u‖² = ‖∇ u‖²` up to the curvature of the bundle.  So the derivatives of a section are bounded by
its image and the section itself, with a constant that only depends on a bound of the curvature.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsCurvatureBound`: a bound of the curvature.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.integral_norm_sq`: the formula of Weitzenböck.
* `FurtherProofs.Orbifold.IsParallelSymbol.norm_sq_jetGradient_le`: Gårding's inequality.
* `FurtherProofs.Orbifold.IsParallelSymbol.norm_le_diracOperator`: the elliptic estimate.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol norm_sq_eq_integral)
open FurtherProofs.Orbifold.MetricBundle

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (symbolMap symbolMap_apply traceForm_apply two_smul_sum_adjoint_apply)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X n} {F : MetricBundle T V} {F' : MetricBundle T W} {N : ℝ}

/-- The curvature of the bundle is at most `N`. -/
structure MetricBundle.IsCurvatureBound (F : MetricBundle T V) (N : ℝ) : Prop where
  nonneg : 0 ≤ N
  norm_extDeriv_le (u : X → V) (hu : F.IsSmooth u) (i j : Fin n) (x : X) :
    ‖F.extDeriv (F.gradient u) i j x‖ ≤ N * ‖u x‖

namespace IsParallelSymbol

variable [I.Boundaryless] [T2Space X] (h : IsParallelSymbol F F' γ)
  (hγ : IsDiracSymbol γ)
include h hγ

/-- **The formula of Weitzenböck** for smooth sections with compact support. -/
theorem integral_norm_sq {u : X → V} (hu : F.IsSmooth u) (hc : HasCompactSupport u) :
    ∫ x, ‖∑ i, γ i (F.deriv i u x)‖ ^ 2 ∂T.volume = ∫ x, ‖F.gradient u x‖ ^ 2 ∂T.volume -
      (∫ x, ⟪u x, ∑ j, ContinuousLinearMap.adjoint (γ j)
        (∑ i, γ i (F.extDeriv (F.gradient u) j i x))⟫ ∂T.volume) / 2 := by
  have hL := isParallelSymbol_iff.1 h
  have hg := isSmooth_gradient hu
  have hDu := hL.isSmooth hg
  have h1 := h.integral_inner hu hDu (.inl hc)
  have h2 := F.integral_inner_divergence hu hg (.inl hc)
  have hi {v : X → V} (hv : F.IsSmooth v) : Integrable (fun x => ⟪u x, v x⟫) T.volume :=
    (hu.contMDiff_inner hv).continuous.integrable_of_hasCompactSupport
      (hc.mono fun x hx h0 => hx ((congrArg (⟪·, v x⟫) h0).trans (inner_zero_left _)))
  set Z : X → V := fun x => ∑ j, ContinuousLinearMap.adjoint (γ j)
    (F'.deriv j (fun x => symbolMap γ (F.gradient u x)) x)
  have hX : F.IsSmooth Z := by
    have h3 := ((isParallelSymbol_iff.1 h.adjoint).isSmooth (isSmooth_gradient hDu)).neg
    refine (congrArg F.IsSmooth (funext fun x => ?_)).mp h3
    simp [Z]
  have hdiv : F.IsSmooth (F.divergence (F.gradient u)) :=
    (congrArg F.IsSmooth (funext fun x => traceForm_apply _)).mp
      (F.isParallel_traceForm.isSmooth (isSmooth_gradient hg))
  have hK (x : X) : ∑ j, ContinuousLinearMap.adjoint (γ j)
      (∑ i, γ i (F.extDeriv (F.gradient u) j i x)) =
        (2 : ℝ) • Z x - (2 : ℝ) • F.divergence (F.gradient u) x := by
    have h3 := two_smul_sum_adjoint_apply hγ fun j i => F.forms.deriv j (F.gradient u) x i
    refine eq_sub_of_add_eq' (h3.symm.trans (congrArg ((2 : ℝ) • ·)
      (Finset.sum_congr rfl fun j _ => congrArg _ ?_)))
    exact (symbolMap_apply γ _).symm.trans (hL.deriv (hg.isDiffAt x) j).symm
  have h3 : ∫ x, ⟪u x, ∑ j, ContinuousLinearMap.adjoint (γ j)
      (∑ i, γ i (F.extDeriv (F.gradient u) j i x))⟫ ∂T.volume = 2 * ∫ x, ⟪u x, Z x⟫ ∂T.volume -
        2 * ∫ x, ⟪u x, F.divergence (F.gradient u) x⟫ ∂T.volume := by
    simp only [hK, inner_sub_right, real_inner_smul_right]
    rw [integral_sub ((hi hX).const_mul 2) ((hi hdiv).const_mul 2), integral_const_mul,
      integral_const_mul]
  have h4 : ∫ x, ‖∑ i, γ i (F.deriv i u x)‖ ^ 2 ∂T.volume = -∫ x, ⟪u x, Z x⟫ ∂T.volume := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h1
    simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, ← real_inner_self_eq_norm_sq]
    rfl
  simp only [real_inner_self_eq_norm_sq] at h2
  rw [h3, h2, h4]
  ring

variable (hN : F.IsCurvatureBound N)
include hN

/-- **Gårding's inequality**, with a constant that only depends on the curvature. -/
theorem norm_sq_jetGradient_le (J : F.jets) : ‖F.jetGradient J‖ ^ 2 ≤
    ‖F.diracOperator γ 0 J‖ ^ 2 + n ^ 2 * N / 2 * ‖F.jetValue J‖ ^ 2 := by
  have c1 : Continuous fun J => ‖F.jetGradient J‖ ^ 2 := F.jetGradient.continuous.norm.pow 2
  have c2 : Continuous fun J =>
      ‖F.diracOperator γ 0 J‖ ^ 2 + n ^ 2 * N / 2 * ‖F.jetValue J‖ ^ 2 :=
    ((F.diracOperator γ 0).continuous.norm.pow 2).add
      ((F.jetValue.continuous.norm.pow 2).const_mul _)
  refine jets_induction (isClosed_le c1 c2) (fun J u hc hJ => ?_) J
  have hu := hJ.isSmooth
  have e1 : F.jetValue J =ᵐ[T.volume] u := hJ.fst_ae_eq
  have e2 : F.jetGradient J =ᵐ[T.volume] F.gradient u := hJ.snd_ae_eq
  rw [norm_sq_eq_integral e2, norm_sq_eq_integral (hJ.coeFn_diracOperator γ),
    norm_sq_eq_integral e1, h.integral_norm_sq hγ hu hc]
  have h1 : ‖∫ x, ⟪u x, ∑ j, ContinuousLinearMap.adjoint (γ j)
      (∑ i, γ i (F.extDeriv (F.gradient u) j i x))⟫ ∂T.volume‖ ≤
        ∫ x, n ^ 2 * N * ‖u x‖ ^ 2 ∂T.volume := by
    refine norm_integral_le_of_norm_le (((hu.memLp 2 hc).integrable_norm_pow
      two_ne_zero).const_mul _) (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans ?_)
    have h2 (j : Fin n) : ‖ContinuousLinearMap.adjoint (γ j)
        (∑ i, γ i (F.extDeriv (F.gradient u) j i x))‖ ≤ n * (N * ‖u x‖) := by
      rw [← norm_neg]
      refine (hγ.adjoint.norm_map j _).trans_le ((norm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (N * ‖u x‖) fun i _ => ?_).trans_eq (by simp)))
      rw [hγ.norm_map]
      exact hN.norm_extDeriv_le u hu j i x
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun j _ => h2 j)) (norm_nonneg _)).trans_eq ?_
    simp
    ring
  rw [integral_const_mul] at h1
  linarith [(Real.le_norm_self _).trans h1]

/-- **The elliptic estimate** of the operator. -/
theorem norm_le_diracOperator (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) (J : F.jets) :
    ‖J‖ ≤ ‖F.diracOperator γ B J‖ + (1 + n ^ 2 * N + ‖B‖) * ‖F.jetValue J‖ := by
  set a := ‖F.diracOperator γ 0 J‖
  set b := ‖F.jetValue J‖
  have hN0 : 0 ≤ n ^ 2 * N := mul_nonneg (by positivity) hN.nonneg
  have hb : 0 ≤ b := norm_nonneg _
  have ha : 0 ≤ a := norm_nonneg _
  have h1 : ‖J‖ ≤ a + (1 + n ^ 2 * N) * b := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h2 : ‖J‖ ^ 2 = b ^ 2 + ‖F.jetGradient J‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 J.1
    have h3 := h.norm_sq_jetGradient_le hγ hN J
    nlinarith [mul_nonneg ha hb, mul_nonneg hN0 (mul_nonneg ha hb), mul_nonneg hN0 (sq_nonneg b),
      mul_nonneg (mul_nonneg hN0 hN0) (sq_nonneg b)]
  have h2 : a ≤ ‖F.diracOperator γ B J‖ + ‖B‖ * b := by
    refine (congrArg norm (eq_sub_of_add_eq (diracOperator_eq_add (B := B) J).symm)).trans_le
      ((norm_sub_le _ _).trans (add_le_add le_rfl (B.le_opNorm _)))
  linarith

end IsParallelSymbol

end FurtherProofs.Orbifold
