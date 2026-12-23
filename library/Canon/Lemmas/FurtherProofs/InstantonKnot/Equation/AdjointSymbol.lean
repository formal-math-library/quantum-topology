/-
The adjoint of the deformation operator on parts of its bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing

/-!
# The adjoint of the symbol of the deformation operator

The adjoint of the deformation operator acts on pairs of a section and a self-dual form.  On pairs
with imaginary values it is a part of the operator with values in the quaternions.

## Main results

* `FurtherProofs.InstantonKnot.toForm_adjoint_imaginarySymbol`: the adjoint of the symbol on
  one-forms with imaginary values.
* `FurtherProofs.InstantonKnot.MetricBundle.IsNonneg.of_isParallel`: the curvature term for a part
  of the bundles.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The adjoint of the symbol on one-forms with imaginary values. -/
theorem toForm_adjoint_imaginarySymbol (k : Fin 4) (a : ImaginaryForm 4) :
    toForm (ContinuousLinearMap.adjoint (imaginarySymbol k) a) =
      ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] k) (toForm a) := by
  obtain ⟨b, rfl⟩ := isDiracSymbol_imaginarySymbol.surjective k a
  rw [isDiracSymbol_imaginarySymbol.adjoint_apply_apply, toForm_imaginarySymbol,
    isDiracSymbol_valueSymbol.adjoint_apply_apply]

/-- The curvature term for a part of the bundles. -/
theorem MetricBundle.IsNonneg.of_isParallel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n} {V V' W W' : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {F : MetricBundle T V} {F' : MetricBundle T V'} {γ : Fin n → V →L[ℝ] W}
    {γ' : Fin n → V' →L[ℝ] W'} {L : V' →ₗᵢ[ℝ] V} {N : W' →ₗᵢ[ℝ] W} (hF : F.IsNonneg γ)
    (hL : IsParallel F' F L.toLinearMap) (h : ∀ i v, N (γ' i v) = γ i (L v)) : F'.IsNonneg γ' :=
  fun x => by
    obtain ⟨k, hk, h1⟩ := hF x
    refine ⟨k, hk, fun p => (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      ?_).trans_le (h1 (L p))⟩
    rw [← N.inner_map_map, h, h]
    exact congrArg (fun q => ⟪γ j (L p), γ i q⟫) (hL.gaugeCurvature hk j i p).symm

end FurtherProofs.InstantonKnot
