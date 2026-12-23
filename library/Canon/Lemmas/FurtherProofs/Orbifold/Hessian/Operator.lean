/-
Operators of first order on the smooth sections of metric bundles over closed orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.SmoothSection
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Green

/-!
# Operators with a parallel symbol over a closed orbifold

A parallel symbol gives an operator of first order between the smooth sections of two metric bundles
over a closed orbifold.  If the symbol is skew, the operator is symmetric.

## Main definition

* `FurtherProofs.Orbifold.IsParallelSymbol.operator`: the operator.

## Main result

* `FurtherProofs.Orbifold.IsParallelSymbol.isSymmetric_operator`: it is symmetric.
-/

open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold.IsParallelSymbol

open InstantonKnot (symbolMap symbolMap_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X]
  {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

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

theorem operator_apply (u : SmoothSection F) (x : X) :
    h.operator u x = ∑ i, γ i (F.deriv i u x) :=
  symbolMap_apply γ _

end Operator

variable {F : MetricBundle T V} {γ : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F γ)

/-- **An operator with a skew parallel symbol is symmetric.** -/
theorem isSymmetric_operator [T2Space X] (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫) :
    h.operator.IsSymmetric := fun u v => by
  borelize X
  have hγ (i : Fin n) (p : V) : ContinuousLinearMap.adjoint (γ i) p = -γ i p :=
    ext_inner_left ℝ fun q => by rw [ContinuousLinearMap.adjoint_inner_right, hs, inner_neg_right]
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  simp only [h.operator_apply]
  rw [h.integral_inner u.isSmooth v.isSmooth (.inl (HasCompactSupport.of_compactSpace _)),
    ← MeasureTheory.integral_neg]
  simp only [hγ, Finset.sum_neg_distrib, inner_neg_right, neg_neg]

end FurtherProofs.Orbifold.IsParallelSymbol
