/-
Operators of first order on the smooth sections of metric bundles over closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Green

/-!
# Operators with a parallel symbol over a closed manifold

A parallel symbol gives an operator of first order between the smooth sections of two metric bundles
over a closed manifold.  If the symbol is skew, the operator is symmetric.  If it has the Clifford
relations, the sum with a symmetric field of linear maps of the fibres is of Dirac type.

## Main definition

* `FurtherProofs.InstantonKnot.IsParallelSymbol.operator`: the operator.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.isSymmetric_operator`: it is symmetric.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isDirac`: operators of Dirac type.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.IsParallelSymbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Operator

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}
  (h : IsParallelSymbol F F' γ)

/-- The operator of first order with a parallel symbol on the smooth sections. -/
def operator : SmoothSection F →ₗ[ℝ] SmoothSection F' where
  toFun u := .mk F' (fun x => symbolMap γ (F.gradient u x))
    ((isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient u.isSmooth))
  map_add' u v := DFunLike.ext _ _ fun x =>
    (congrArg (symbolMap γ) (MetricBundle.gradient_add (u.isSmooth.isDiffAt x)
      (v.isSmooth.isDiffAt x))).trans (map_add _ _ _)
  map_smul' c u := DFunLike.ext _ _ fun x =>
    (congrArg (symbolMap γ) (MetricBundle.gradient_const_smul (u.isSmooth.isDiffAt x) c)).trans
      (map_smul _ _ _)

theorem operator_apply (u : SmoothSection F) (x : M) :
    h.operator u x = ∑ i, γ i (F.deriv i u x) :=
  symbolMap_apply γ _

end Operator

variable {F : MetricBundle T V} {γ : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F γ)
  (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫)
include hs

/-- **An operator with a skew parallel symbol is symmetric.** -/
theorem isSymmetric_operator : h.operator.IsSymmetric := fun u v => by
  borelize M
  have hγ (i : Fin n) (p : V) : ContinuousLinearMap.adjoint (γ i) p = -γ i p :=
    ext_inner_left ℝ fun q => by rw [ContinuousLinearMap.adjoint_inner_right, hs, inner_neg_right]
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  simp only [h.operator_apply]
  rw [h.integral_inner u.isSmooth v.isSmooth (.inl (HasCompactSupport.of_compactSpace _)),
    ← integral_neg]
  simp only [hγ, Finset.sum_neg_distrib, inner_neg_right, neg_neg]

/-- **Operators of Dirac type.**  The sum of an operator with a skew parallel symbol with the
Clifford relations and of a field of linear maps of the fibres is a system of Dirac type in the
charts, if it is symmetric. -/
theorem exists_isDirac
    (hcl : ∀ i j p, γ i (γ j p) + γ j (γ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {D : End ℝ (SmoothSection F)} (hD : D.IsSymmetric) {Y : M → V →ₗ[ℝ] V}
    (hY : ∀ u x, D u x = h.operator u x + Y x (u x)) :
    ∃ a b, F.readings.IsDirac (finBasis ℝ E) D a b := by
  have hYs : ∀ u, F.IsSmooth u → F.IsSmooth fun x => Y x (u x) := fun u hu => by
    have h1 := (D (.mk F u hu)).isSmooth.sub (h.operator (.mk F u hu)).isSmooth
    refine (congrArg F.IsSmooth (funext fun x => ?_)).mp h1
    rw [hY, add_sub_cancel_left]
    rfl
  exact MetricBundle.exists_isDirac hs hcl (fun k x hk => h.turn hk)
    (Y := fun x => (Y x).toContinuousLinearMap)
    (fun k p => MetricBundle.contMDiffOn_turn_comp hYs k p)
    (fun u x => (hY u x).trans (congrArg (· + _) (h.operator_apply u x))) hD

end FurtherProofs.InstantonKnot.IsParallelSymbol

end
