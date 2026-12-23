/-
Parallel symbols between bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms

/-!
# Parallel symbols over orbifolds

A differential operator of first order `u ↦ ∑ i, γ i (∇ i u)` between two bundles over an orbifold is
given by its symbol `γ`.  The operators of Riemannian geometry have symbols which are parallel on the
manifold over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.IsParallelSymbol`: parallel symbols.

## Main results

* `FurtherProofs.Orbifold.isParallelSymbol_iff`: the map of one-forms is parallel.
* `FurtherProofs.Orbifold.IsParallelSymbol.adjoint`: the symbol of the formal adjoint.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (symbolMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}

/-- The symbol `γ` is turned by the gauges in the same way as the frame, and it is parallel for the
connections. -/
def IsParallelSymbol (F : MetricBundle T V) (F' : MetricBundle T W) (γ : Fin n → V →L[ℝ] W) :
    Prop := InstantonKnot.IsParallelSymbol F.cover F'.cover γ

variable [FiniteDimensional ℝ V]

/-- **A symbol is parallel if its map of one-forms is so.** -/
theorem isParallelSymbol_iff :
    IsParallelSymbol F F' γ ↔ IsParallel F.forms F' (symbolMap γ) :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  InstantonKnot.isParallelSymbol_iff

variable [FiniteDimensional ℝ W]

/-- The adjoint of a parallel linear map is parallel. -/
theorem IsParallel.adjoint {L : V →L[ℝ] W} (hL : IsParallel F F' L) :
    IsParallel F' F (ContinuousLinearMap.adjoint L : W →L[ℝ] V) :=
  InstantonKnot.IsParallel.adjoint hL

/-- **The symbol of the formal adjoint is parallel.** -/
theorem IsParallelSymbol.adjoint (h : IsParallelSymbol F F' γ) :
    IsParallelSymbol F' F fun i => -ContinuousLinearMap.adjoint (γ i) :=
  InstantonKnot.IsParallelSymbol.adjoint h

end FurtherProofs.Orbifold
