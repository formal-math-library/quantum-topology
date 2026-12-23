import Canon.Lemmas.SingularCohomology.Chains

/-!
# Rational cohomology is the dual of rational homology

For a space `X` in `Type`, the singular cohomology `singularCohomologyB ℚ X ℚ k`, cocycles
modulo coboundaries of rational functions on singular simplices, is the dual of Mathlib's
singular homology of `X` with coefficients in `ℚ`,
`((singularHomologyFunctor (ModuleCat ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)`.

* `AlgebraicTopology.singularCohomologyRatEquivDual X k`: the isomorphism, the Kronecker
  pairing, which is bijective over a field.
-/

open CategoryTheory

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable (X : Type) [TopologicalSpace X] (k : ℕ)

/-- The rational singular homology of `X` with Mathlib's coefficient module `ℚ` is that with the
coefficient module `ULift ℚ`, by which the Kronecker pairing is stated. -/
def singularHomologyRatULiftEquiv :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))
      ≃ₗ[ℚ] (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of X)) :=
  singularHomologyLinearEquivOfCoefficients
    (A := ModuleCat.of ℚ ℚ) (B := ModuleCat.of ℚ (ULift.{0} ℚ)) ULift.moduleEquiv.symm k X

/-- **Universal coefficients over `ℚ`.**  The rational singular cohomology of `X` in degree `k`
is the dual of the rational singular homology of `X` in degree `k`: the class of a cocycle goes
to its evaluation on cycles. -/
def singularCohomologyRatEquivDual :
    singularCohomologyB ℚ X ℚ k ≃ₗ[ℚ] Module.Dual ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
  (LinearEquiv.ofBijective (singularCohomologyB.kronecker ℚ X ℚ k)
    (singularCohomologyB.kronecker_bijective_of_field ℚ X ℚ k)).trans
    ((singularHomologyRatULiftEquiv X k).symm.arrowCongr (LinearEquiv.refl ℚ ℚ))

end FurtherProofs.DInvariant.AlgebraicTopology
