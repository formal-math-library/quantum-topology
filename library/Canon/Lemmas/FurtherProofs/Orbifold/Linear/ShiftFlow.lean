/-
The shifts of an operator over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.OrderZero

/-!
# Shifts of operators of Dirac type over closed orbifolds

An operator of Dirac type and its shifts by multiples of the identity have the same principal part.

## Main result

* `FurtherProofs.Orbifold.IsParallelSymbol.isExtension_add_smul`: the part of order zero of a
  shift.
-/

open scoped Manifold
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V}

/-- The part of order zero of a shift. -/
theorem IsParallelSymbol.isExtension_add_smul (h : IsParallelSymbol F F β) (s : ℝ) :
    IsExtension β (s • ContinuousLinearMap.id ℝ _) (h.operator + s • LinearMap.id) := by
  intro J v hJ
  rw [F.diracOperator_eq_add]
  filter_upwards [Lp.coeFn_add (F.diracOperator β 0 J) (s • F.jetValue J),
    hJ.coeFn_diracOperator β, Lp.coeFn_smul s (F.jetValue J), hJ.fst_ae_eq] with y h1 h2 h3 h4
  refine h1.trans ?_
  rw [Pi.add_apply, h2, h3, Pi.smul_apply]
  exact congrArg₂ (· + ·) (h.operator_apply v y).symm (congrArg (s • ·) h4)

end FurtherProofs.Orbifold
