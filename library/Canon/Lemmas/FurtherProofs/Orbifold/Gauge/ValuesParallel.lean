/-
Parallel maps after symbols over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ValuesParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol

/-!
# Parallel maps after symbols

The composition of a parallel symbol between bundles over an orbifold with a parallel map is
parallel.

## Main result

* `FurtherProofs.Orbifold.IsParallel.comp_symbol`: a symbol followed by a parallel map.
-/

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V W W' : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] {F : MetricBundle T V} {F' : MetricBundle T W} {F'' : MetricBundle T W'}

/-- The composition of a parallel symbol with a parallel map. -/
theorem IsParallel.comp_symbol {L : W →L[ℝ] W'} {γ : Fin n → V →L[ℝ] W}
    (hL : IsParallel F' F'' L) (hγ : IsParallelSymbol F F' γ) :
    IsParallelSymbol F F'' fun i => L ∘L γ i :=
  InstantonKnot.IsParallel.comp_symbol hL hγ

end FurtherProofs.Orbifold
