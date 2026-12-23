/-
Negative definite fillings with a given lower bound on the square plus the second Betti number.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.FloerAnalysis.RelativeClass
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.FloerTheory.NegativeDefinite.Raises
import Canon.Manifold.OrientedBoundary
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Fillings that bound correction terms

The bound for negative definite fillings is used on the Poincaré sphere and on a lens space only
through the largest value of `c₁(s)² + b₂(X)` that some filling gives to a `Spin^c` structure.

## Main definitions

* `FloerTheory.Poincare.HasFillingAtLeast M t c`: some negative definite filling gives `t` a value
  of at least `c`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FloerAnalysis

noncomputable section

namespace FloerTheory.Poincare

/-- The manifold `M` is the boundary of a negative definite four-manifold with a `Spin^c`
structure that restricts to `t` and has `c₁² + b₂ ≥ c`. -/
def HasFillingAtLeast (M : BordismB.ClosedOrientedManifold 3)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (c : ℚ) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
    (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
    (oX : Manifold.Orientation (𝓡∂ 4) X) (j : M.carrier → X) (s : SpinCStructure oX) (q : ℚ),
    M.orientation.IsBoundary j oX ∧ IsNegativeDefinite oX ∧ RestrictsTo M.orientation j s t ∧
      IsChernSquare oX s q ∧ c ≤ q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2)

end FloerTheory.Poincare

end
