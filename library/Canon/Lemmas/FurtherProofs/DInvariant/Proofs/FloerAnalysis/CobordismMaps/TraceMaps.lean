import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The cylinder and the handle in the trace of a tube

The handle goes into the trace by the rounding map, the cylinder by the inclusion off the
attaching region and by the rounding map in handle coordinates near it.  The first is a closed
embedding, both are smooth with injective differentials off the corners, and they cover the
trace and meet exactly in the attaching region.

## Main definitions

* `FloerAnalysis.traceHandle T`, `FloerAnalysis.traceCylinder T`.
-/

open Set Filter Function Module

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant

/-- If the composite `g ∘ f` agrees near `x` with a map of injective differential at `x`, then
`f` has injective differential at `x`. -/
theorem Manifold.injective_mfderiv_of_comp_eventuallyEq {E E' E'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {I'' : ModelWithCorners ℝ E'' H''} {M M' M'' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace M'']
    [ChartedSpace H'' M''] {f : M → M'} {g : M' → M''} {Φ : M → M''} {x : M}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I'' g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] Φ) (hΦ : Function.Injective (mfderiv I I'' Φ x)) :
    Function.Injective (mfderiv I I' f x) := by
  intro v w hvw
  refine hΦ ?_
  rw [← h.mfderiv_eq, mfderiv_comp x hg hf]
  exact congrArg (mfderiv I' I'' g (f x)) hvw

end FurtherProofs.DInvariant

namespace FurtherProofs.DInvariant.FloerAnalysis

/-- The identification of the plane with `ℂ`. -/
@[reducible]
def planeIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

end FurtherProofs.DInvariant.FloerAnalysis

end
