/-
Parallel symbols on subbundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prod
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol

/-!
# Parallel symbols on subbundles over orbifolds

A parallel symbol which carries a subbundle to a subbundle is a parallel symbol between these.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsInvariant.prod`: the sum of two subbundles.
* `FurtherProofs.Orbifold.IsParallelSymbol.restrict`: symbols on subbundles.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (pairsIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {V₀ : Submodule ℝ V} {W₀ : Submodule ℝ W}

/-- The sum of two subbundles. -/
theorem MetricBundle.IsInvariant.prod (h : F.IsInvariant V₀) (h' : F'.IsInvariant W₀) :
    (F.prod F').IsInvariant (pairsIn V₀ W₀) :=
  InstantonKnot.MetricBundle.IsInvariant.prod h h'

/-- **A parallel symbol on subbundles.** -/
theorem IsParallelSymbol.restrict [FiniteDimensional ℝ V] {γ : Fin n → V →L[ℝ] W}
    (hγ : IsParallelSymbol F F' γ) (h : F.IsInvariant V₀) (h' : F'.IsInvariant W₀)
    (h₀ : ∀ i, ∀ p ∈ V₀, γ i p ∈ W₀) :
    IsParallelSymbol (MetricBundle.restrict h) (MetricBundle.restrict h')
      fun i => (γ i).restrict (h₀ i) :=
  InstantonKnot.IsParallelSymbol.restrict hγ h h' h₀

end FurtherProofs.Orbifold
