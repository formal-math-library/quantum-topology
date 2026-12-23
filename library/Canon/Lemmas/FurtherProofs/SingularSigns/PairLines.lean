/-
The operators over the cylinder of an orbifold on forms and on pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LinePairs

/-!
# Operators over the cylinder on pairs

## Main results

* `FurtherProofs.Orbifold.SliceDatum.pairLine`: the operator `d/dt + D₀ + b t` on pairs over the
  cylinder.
* `FurtherProofs.Orbifold.toPairs_line_eq`: the operators over the cylinder on forms and on pairs.
-/

open scoped Manifold Quaternion BoundedContinuousFunction
open SingularInstanton MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (cylinderSymbol imaginary pairSymbol pairsIn valuesIn)

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)}

variable (N) in
/-- The operator `d/dt + D₀ + b t` on pairs over the cylinder. -/
def SliceDatum.pairLine (b : ℝ →ᵇ N.ZeroTerm) : N.bundle.imaginaryPairs.cylinder.jets →L[ℝ]
    Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 N.frame.cylinder.volume :=
  N.bundle.imaginaryPairs.lineOperator (Ψ := N.frame.cylinderEnd 1 (one_mul 1))
    N.bundle.imaginaryPairs.cylinder (cylinderSymbol pairSymbol) (.id ℝ _) (.id ℝ _) b

/-- The operators over the cylinder on forms and on pairs. -/
theorem toPairs_line_eq (b : ℝ →ᵇ N.ZeroTerm)
    (J : N.bundle.cylinder.imaginaryForms.jets) :
    toPairs N.frame (N.line b J) = N.pairLine b (N.bundle.toPairJets J) := by
  have h1 (f : Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 N.frame.cylinder.volume) :
      (ContinuousLinearMap.id ℝ (pairsIn imaginary (valuesIn 3 imaginary))).compLpL 2
        N.frame.cylinder.volume f = f := Lp.ext (ContinuousLinearMap.coeFn_compLpL _ f)
  refine (SliceDatum.toPairs_line b J).trans
    (Eq.trans ?_ (MetricBundle.diracOperator_eq_add _).symm)
  exact congrArg (_ + ·)
    ((h1 _).trans (congrArg (N.bundle.imaginaryPairs.sliceTerm b) (h1 _))).symm

end FurtherProofs.Orbifold
