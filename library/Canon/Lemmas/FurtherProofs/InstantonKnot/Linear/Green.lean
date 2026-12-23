/-
Green's identity for operators of Dirac type between metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator

/-!
# Green's identity

Integration by parts shows that the operator with the symbol `-(γ i)†` and the part `B†` of order
zero is the formal adjoint of the operator of Dirac type with a parallel symbol `γ` and the part `B`
of order zero.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.formalAdjoint`: the formal adjoint.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.integral_inner`: Green's identity for smooth
  sections.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.inner_diracOperator`: Green's identity.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W}
  {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

/-- **The formal adjoint** of the operator with symbol `γ` and part `B` of order zero. -/
def MetricBundle.formalAdjoint (F' : MetricBundle T W) (γ : Fin n → V →L[ℝ] W)
    (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) : F'.jets →L[ℝ] Lp V 2 T.volume :=
  F'.diracOperator (fun i => -ContinuousLinearMap.adjoint (γ i)) (ContinuousLinearMap.adjoint B)

namespace IsParallelSymbol

variable (h : IsParallelSymbol F F' γ)
include h

/-- **Green's identity** for smooth sections. -/
theorem integral_inner {u : M → V} {v : M → W} (hu : F.IsSmooth u) (hv : F'.IsSmooth v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪∑ i, γ i (F.deriv i u x), v x⟫ ∂T.volume =
      -∫ x, ⟪u x, ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i v x)⟫ ∂T.volume := by
  set L := ContinuousLinearMap.adjoint (symbolMap γ)
  have hL : IsParallel F' F.forms (L : W →ₗ[ℝ] PiLp 2 fun _ : Fin n => V) :=
    (isParallelSymbol_iff.1 h).adjoint
  have h1 := F.integral_inner_divergence hu (hL.isSmooth hv)
    (hc.imp_right fun hc => hc.comp_left (map_zero L))
  have h2 (x : M) : F.divergence (fun y => L (v y)) x =
      ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i v x) :=
    Finset.sum_congr rfl fun i _ => by
      have h3 := hL.deriv (hv.isDiffAt x) i
      rw [← adjoint_symbolMap_apply]
      exact congrArg (fun a : PiLp 2 fun _ : Fin n => V => a i) h3
  simp only [ContinuousLinearMap.coe_coe, h2] at h1
  rw [h1, neg_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [L]
  rw [ContinuousLinearMap.adjoint_inner_right, symbolMap_apply]
  rfl

/-- **Green's identity.** -/
theorem inner_diracOperator (J : F.jets) (K : F'.jets) :
    ⟪F.diracOperator γ B J, F'.jetValue K⟫ = ⟪F.jetValue J, F'.formalAdjoint γ B K⟫ := by
  refine MetricBundle.jets_induction (isClosed_eq ((F.diracOperator γ B).continuous.inner
    continuous_const) (F.jetValue.continuous.inner continuous_const)) (fun J u _ hJ => ?_) J
  refine MetricBundle.jets_induction (isClosed_eq (continuous_const.inner F'.jetValue.continuous)
    (continuous_const.inner (F'.formalAdjoint γ B).continuous)) (fun K v hv hK => ?_) K
  rw [MetricBundle.formalAdjoint, MetricBundle.diracOperator_eq_add,
    MetricBundle.diracOperator_eq_add K, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  refine congrArg (· + _) ?_
  have h1 := h.integral_inner hJ.isSmooth hK.isSmooth (.inr hv)
  rw [L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans (h1.trans ?_)
  · filter_upwards [hJ.coeFn_diracOperator γ, hK.fst_ae_eq] with x h1 h2
    exact congrArg₂ _ h1 h2
  · rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_diracOperator fun i => -ContinuousLinearMap.adjoint (γ i),
      hJ.fst_ae_eq] with x h1 h2
    simp only [h1, _root_.neg_apply, Finset.sum_neg_distrib, inner_neg_right]
    exact congrArg (fun p => -⟪p, _⟫) h2.symm

end IsParallelSymbol

end FurtherProofs.InstantonKnot
