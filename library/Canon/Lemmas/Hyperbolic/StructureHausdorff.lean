/-
The topology of a space with a complete hyperbolic structure.
-/
import Canon.Lemmas.Hyperbolic.StructureTransport
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Spaces with a complete hyperbolic structure are Hausdorff and second countable

* `Hyperbolic.CompleteStructure.t2Space_and_secondCountableTopology`: a space with a complete
  hyperbolic structure is Hausdorff and its topology has a countable basis.

This file serves the definition of the hyperbolic structure of a complete structure
(`Hyperbolic.CompleteStructure.developingPair`), which needs both facts.
-/

open Metric Set

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- A space with a complete hyperbolic structure is Hausdorff and its topology has a countable
basis: it is homeomorphic to the orbit space of `H³` by a group that acts properly
discontinuously by isometries. -/
theorem t2Space_and_secondCountableTopology (S : CompleteStructure X) :
    T2Space X ∧ SecondCountableTopology X := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have hfin : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : S.Γ | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite :=
    fun c r => ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩
  have : ProperlyDiscontinuousSMul S.Γ UpperHalfSpace :=
    properlyDiscontinuousSMul_of_finite_closedBall hfin
  have : SecondCountableTopology (MulAction.orbitRel.Quotient S.Γ UpperHalfSpace) :=
    ContinuousConstSMul.secondCountableTopology
  exact ⟨S.homeomorph.symm.t2Space, S.homeomorph.secondCountableTopology⟩

end CompleteStructure

end Hyperbolic
