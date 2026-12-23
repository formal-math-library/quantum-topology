/-
The deformation operator on one-forms with imaginary values over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol

/-!
# The deformation operator on imaginary forms over orbifolds

The deformation operator of a connection carries one-forms with imaginary values to pairs of an
imaginary section and an imaginary self-dual two-form.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.imaginaryValues`: the bundle of the pairs.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isParallelSymbol_imaginarySymbol`: the symbol is
  parallel.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm imaginarySymbol toForm valuesIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The sections of a tensor product with values in a subbundle. -/
theorem MetricBundle.IsInvariant.tensor {n m : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V₀ : Submodule ℝ V}
    {F : MetricBundle T V} (h : F.IsInvariant V₀) (Q : MatrixBundle T m) :
    (F.tensor Q).IsInvariant (valuesIn m V₀) :=
  InstantonKnot.MetricBundle.IsInvariant.tensor h Q.cover

namespace QuaternionBundle

variable {T : MetricFrame I X 4}

/-- The bundle of the pairs of an imaginary section and an imaginary self-dual form. -/
def imaginaryValues (F : QuaternionBundle T) : MetricBundle T (ImaginaryForm 4) :=
  MetricBundle.restrict (F.isInvariant_imaginary.tensor T.values)

variable {F : QuaternionBundle T}

/-- The inclusion of the pairs with imaginary values is parallel. -/
theorem isParallel_toForm_values :
    IsParallel F.imaginaryValues F.values (toForm (n := 4)).toLinearMap :=
  MetricBundle.isParallel_subtype (F.isInvariant_imaginary.tensor T.values)

/-- **The symbol is parallel.** -/
theorem isParallelSymbol_imaginarySymbol :
    IsParallelSymbol F.imaginaryForms F.imaginaryValues imaginarySymbol :=
  InstantonKnot.QuaternionBundle.isParallelSymbol_imaginarySymbol (F := F.onCover)

end QuaternionBundle

end FurtherProofs.Orbifold
