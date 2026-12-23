/-
The elliptic estimate on a compact set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator

/-!
# The elliptic estimate on a compact set

On the sections with support in a compact set an operator of Dirac type bounds the covariant
derivative up to the section itself, without any bound of the curvature elsewhere.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_norm_jetSmul_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol norm_sq_eq_integral)
open FurtherProofs.InstantonKnot.MetricBundle

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W} {θ : M → ℝ}

/-- **The elliptic estimate on a compact set.** -/
theorem IsParallelSymbol.exists_norm_jetSmul_le (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hθ : IsBoundedCutoff T.frame θ) (hc : HasCompactSupport θ) :
    ∃ C, ∀ J, ‖F.jetSmul hθ J‖ ≤
      C * (‖F.diracOperator γ 0 (F.jetSmul hθ J)‖ + ‖F.jetValue (F.jetSmul hθ J)‖) := by
  obtain ⟨R, hR⟩ := F.exists_norm_curvatureMap_le (K := tsupport θ) hc
  set N := |R|
  refine ⟨1 + n ^ 2 * N, fun J => ?_⟩
  set K := F.jetSmul hθ J
  suffices h1 : ‖F.jetGradient K‖ ^ 2 ≤
      ‖F.diracOperator γ 0 K‖ ^ 2 + n ^ 2 * N / 2 * ‖F.jetValue K‖ ^ 2 by
    set a := ‖F.diracOperator γ 0 K‖
    set b := ‖F.jetValue K‖
    have hN : 0 ≤ n ^ 2 * N := by positivity
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h2 : ‖K‖ ^ 2 = b ^ 2 + ‖F.jetGradient K‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 K.1
    nlinarith [mul_nonneg ha hb, mul_nonneg hN (mul_nonneg ha hb), mul_nonneg hN (sq_nonneg b),
      mul_nonneg hN (sq_nonneg a), mul_nonneg (mul_nonneg hN hN) (sq_nonneg (a + b))]
  have c1 : Continuous fun J => ‖F.jetGradient (F.jetSmul hθ J)‖ ^ 2 := by fun_prop
  have c2 : Continuous fun J => ‖F.diracOperator γ 0 (F.jetSmul hθ J)‖ ^ 2 +
      n ^ 2 * N / 2 * ‖F.jetValue (F.jetSmul hθ J)‖ ^ 2 := by fun_prop
  refine jets_induction (isClosed_le c1 c2) (fun J u hcu hJ => ?_) J
  set v : M → V := θ • u
  have hK : F.IsJet (F.jetSmul hθ J).1 v := hJ.smulJet hθ
  have hv := hK.isSmooth
  have hcv : HasCompactSupport v := hcu.smul_left
  have e1 : F.jetValue (F.jetSmul hθ J) =ᵐ[T.volume] v := hK.fst_ae_eq
  have e2 : F.jetGradient (F.jetSmul hθ J) =ᵐ[T.volume] F.gradient v := hK.snd_ae_eq
  rw [norm_sq_eq_integral e2, norm_sq_eq_integral (hK.coeFn_diracOperator γ),
    norm_sq_eq_integral e1, h.integral_norm_sq hγ hv hcv]
  have h1 : ‖∫ x, ⟪v x, ∑ j, ContinuousLinearMap.adjoint (γ j)
      (∑ i, γ i (F.extDeriv (F.gradient v) j i x))⟫ ∂T.volume‖ ≤
        ∫ x, n ^ 2 * N * ‖v x‖ ^ 2 ∂T.volume := by
    refine norm_integral_le_of_norm_le (((hv.memLp 2 hcv).integrable_norm_pow
      two_ne_zero).const_mul _) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport θ
    · refine (norm_inner_le_norm _ _).trans ?_
      have h2 (j : Fin n) : ‖ContinuousLinearMap.adjoint (γ j)
          (∑ i, γ i (F.extDeriv (F.gradient v) j i x))‖ ≤ n * (N * ‖v x‖) := by
        rw [← norm_neg]
        refine (hγ.adjoint.norm_map j _).trans_le ((norm_sum_le _ _).trans
          ((Finset.sum_le_card_nsmul _ _ (N * ‖v x‖) fun i _ => ?_).trans_eq (by simp)))
        rw [hγ.norm_map, F.extDeriv_gradient (hv.isSmoothAt x)]
        exact (F.curvatureMap j i x).le_of_opNorm_le ((hR x hx j i).trans (le_abs_self R)) _
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_card_nsmul _ _ _ fun j _ => h2 j)) (norm_nonneg _)).trans_eq ?_
      simp
      ring
    · have h2 : v x = 0 := by
        show θ x • u x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
      rw [h2, inner_zero_left, norm_zero, norm_zero]
      simp
  rw [integral_const_mul] at h1
  linarith [(Real.le_norm_self _).trans h1]

end FurtherProofs.InstantonKnot
