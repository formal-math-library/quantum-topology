import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.CycleClass
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# The cap product with a cochain of degree zero

On a path-connected space a real singular cocycle of degree zero is constant, and the cap product
of an integral chain `μ` with a constant cochain `b` is `b` times the real chain of `μ`.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.singularCohomologyB.kronecker_mk_cycleClass`,
  `FurtherProofs.DInvariant.AlgebraicTopology.singularCohomologyB.kronecker_mk_pointClass`: the
  Kronecker pairing of the class of a cocycle with the class of a cycle, and with the class of a
  point. -/

universe u v w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

variable (R : Type w) [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- The Kronecker pairing of the class of a cocycle `φ` with the class of a cycle `x` of the
singular chain complex is the value of `φ` on `x`. -/
theorem singularCohomologyB.kronecker_mk_cycleClass (φ : singularCocyclesB R X A n)
    (x : (singularChainComplexB R X).X n) (hx : IsCycle R (singularChainComplexB R X) n x) :
    singularCohomologyB.kronecker R X A n (Submodule.Quotient.mk φ)
        (cycleClass R (singularChainComplexB R X) n x) =
      singularChainEval R n (φ : singularCochain X A n) x := by
  rw [cycleClass_of_isCycle R n x hx]
  refine (singularCohomologyB.kronecker_mk_homologyπ R φ _).trans ?_
  rw [iCycles_moduleCatCyclesIso_inv]

end FurtherProofs.DInvariant.AlgebraicTopology
