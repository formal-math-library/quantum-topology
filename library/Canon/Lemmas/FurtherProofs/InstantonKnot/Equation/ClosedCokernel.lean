/-
The cokernel of the linearised equation on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothCokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing

/-!
# The cokernel on closed manifolds

On a closed manifold the linearised equation of anti-self-duality with gauge fixing is onto if the
adjoint equation has no smooth solution except zero.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.surjective_deformationOperator_of_forall`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A : M → FormSpace}

/-- **The deformation operator is onto** if the adjoint equation has no solution except zero. -/
theorem QuaternionBundle.surjective_deformationOperator_of_forall (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (h : ∀ w, F.values.IsSmooth w → (∀ x i, (w x i).re = 0) →
      (∀ x, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
        ((F.recentre hA.1).values.deriv i w x) = 0) → w = 0) :
    Function.Surjective (F.deformationOperator hA hb) := by
  set D := F.deformationOperator hA hb
  have hcl : IsClosed (D.range : Set (Lp (ImaginaryForm 4) 2 T.volume)) :=
    (QuaternionBundle.isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace
      isDiracSymbol_imaginarySymbol _).1.isClosed_range
  have : CompleteSpace D.range := hcl.completeSpace_coe
  refine LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2
    fun q hq => ?_))
  obtain ⟨w, hw, hre, hqw, h0⟩ := QuaternionBundle.exists_isSmooth_of_inner_deformationOperator
    hA _ fun J => (real_inner_comm _ _).trans (hq _ ⟨J, rfl⟩)
  refine Lp.ext ?_
  filter_upwards [hqw, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h3 h4
  rw [h4]
  exact toForm.injective (h3.trans ((congrFun (h w hw hre h0) x).trans (map_zero _).symm))

end FurtherProofs.InstantonKnot
