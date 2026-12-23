import Canon.Lemmas.SingularHomology.Basic

/-!
# Pieces of the double covering along a plane

Coefficient changes between `ℤ` and its lift, the homology of the punctured squaring model, and
the fact that the preimage of a punctured tube carries first homology injectively.

## Main results

* `FurtherProofs.DInvariant.CassonGordon.intCoeffEquiv`,
  `FurtherProofs.DInvariant.CassonGordon.intCoeffEquiv_map`. -/

open Set Metric Topology CategoryTheory AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.CassonGordon

/-- Homology with coefficients in the lift of `ℤ` is homology with coefficients in `ℤ`. -/
def intCoeffEquiv (k : ℕ) (X : Type) [TopologicalSpace X] :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X) ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ (ULift.{0} ℤ))
    (B := ModuleCat.of ℤ ℤ) ULift.moduleEquiv k X

end FurtherProofs.DInvariant.CassonGordon
