/-
The symbol of the extended Hessian over a three-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prod
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol

/-!
# The symbol of the extended Hessian over an orbifold

The operator `(f, a) ↦ (div a, curl a - grad f)` on pairs of a function and a one-form over an
orbifold of dimension three has the same symbol as over a manifold.

## Main result

* `FurtherProofs.Orbifold.isParallelSymbol_hessianSymbol`: it is parallel.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (hessianSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The symbol is parallel.** -/
theorem isParallelSymbol_hessianSymbol (F : MetricBundle T V) :
    IsParallelSymbol (F.prod F.forms) (F.prod F.forms) (hessianSymbol V) :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  InstantonKnot.isParallelSymbol_hessianSymbol F.cover

end FurtherProofs.Orbifold
