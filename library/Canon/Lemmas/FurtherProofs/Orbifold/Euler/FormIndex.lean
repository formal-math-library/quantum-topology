/-
The index of the deformation operator on real one-forms of a manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedIndex
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weight

/-!
# The index of real one-forms

On a four-manifold with cylindrical ends the operator `(d*, d⁺)` on real one-forms has an index for
the weights which fall slowly in the direction of the time.  The degree of the map of a bordism for
the canonical gradings is this index modulo two, up to the number of the ends.

## Main definitions

* `FurtherProofs.Orbifold.HasSlope Φ φ c`: functions which are multiples of the time far out.
* `FurtherProofs.Orbifold.HasFormIndex Φ k`: the index is `k`.
* `FurtherProofs.Orbifold.MetricFrame.harmonicRank T`: the number of harmonic functions and
  one-forms on a closed three-manifold.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (valueSymbol)

open FurtherProofs.Orbifold.MetricBundle

/-- The number of independent harmonic functions and one-forms. -/
def MetricFrame.harmonicRank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
        [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
    (T : MetricFrame I N 3) : ℕ :=
  finrank ℝ (LinearMap.ker (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*}

/-- Far out on the ends the derivative of `φ` in the direction of the time is `c`, and those along
the
slices are zero. -/
def HasSlope (Φ : κ → T.End J) (φ : M → ℝ) (c : ℝ) : Prop :=
  ∃ R, ∀ k (p : ℝ × (Φ k).Slice), R < (Φ k).sign * p.1 → ∀ i,
    T.frameDeriv i φ ((Φ k).map p) = (Pi.single 0 c : Fin 4 → ℝ) i

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The index of real one-forms** is `k`: the operator `(d*, d⁺)` has this index for all functions
`φ` which fall slowly in the direction of the time, on the one-forms whose products with the
exponential of `-φ` are of class `L²_1`. -/
def HasFormIndex (Φ : κ → T.End J) (k : ℤ) : Prop :=
  ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ φ (hφ : T.IsExponent φ), HasSlope Φ φ (-δ) →
    IsFredholm ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) hφ)) ∧
    ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) hφ)).toLinearMap.index = k

end FurtherProofs.Orbifold
