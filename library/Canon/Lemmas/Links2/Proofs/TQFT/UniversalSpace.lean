/-
The state space of the universal construction in the proofs is the official one.
-/
import Canon.Other.Proofs.TQFT.UniversalConstruction
import Canon.Published2.UniversalConstruction

/-!
# The universal construction

Both in the proofs and in the official definitions the universal construction divides the formal
combinations of states by those that pair to zero with every test. The modules are isomorphic, by
the isomorphism that keeps the vectors of the states, and it keeps the linear forms of the tests.

## Main results

* `Published2.Links.UniversalSpace.spaceEquiv`: the isomorphism of the modules.
* `Published2.Links.UniversalSpace.spaceEquiv_vector`: the vectors of the states.
* `Published2.Links.UniversalSpace.evaluate_spaceEquiv`: the linear forms of the tests.
-/

noncomputable section

namespace Published2.Links.UniversalSpace

variable {k A B : Type*} [CommRing k] (Z : A → B → k)

/-- The combinations that pair to zero with every test are the same. -/
theorem ker_eq_kernel :
    LinearMap.ker (Finsupp.linearCombination k fun b a ↦ Z a b) =
      UniversalConstruction.kernel fun b a ↦ Z a b := by
  ext x
  rw [UniversalConstruction.kernel, Submodule.mem_iInf, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [LinearMap.mem_ker]
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

/-- **The state space** of the universal construction in the proofs is the official one. -/
def spaceEquiv : Canon.universalSpace Z ≃ₗ[k] UniversalConstruction.Space fun b a ↦ Z a b :=
  Submodule.quotEquivOfEq _ _ (ker_eq_kernel Z)

/-- **The vector of a state** is the official one. -/
@[simp]
theorem spaceEquiv_vector (b : B) :
    spaceEquiv Z (Canon.universalSpace.vector Z b) = UniversalConstruction.vector _ b :=
  rfl

/-- **The linear form of a test** is the official one. -/
@[simp]
theorem evaluate_spaceEquiv (a : A) (x : Canon.universalSpace Z) :
    UniversalConstruction.evaluate _ a (spaceEquiv Z x) = Canon.universalSpace.evaluate a x := by
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  change Finsupp.linearCombination k (fun b ↦ Z a b) x =
    Finsupp.linearCombination k (fun b a ↦ Z a b) x a
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

end Published2.Links.UniversalSpace

end
