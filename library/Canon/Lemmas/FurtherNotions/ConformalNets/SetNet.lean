/-
The finite conformal net of a finite set.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantFinite
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# The finite conformal net of a finite set

The functions on a finite set are a finite conformal net, and the permutations of a set are
automorphisms of its net.

## Main definitions

* `FurtherNotions.ConformalNets.setNet`: the net.
* `FurtherNotions.ConformalNets.permutationIso`: the automorphisms.
-/

open VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {X : Type} [DecidableEq X]

/-- The functions on a finite set, as a finite conformal net. -/
def setNet (X : Type) [DecidableEq X] [Finite X] : FiniteNet :=
  ⟨constantNet X, isConformal_constantNet, isFinite_constantNet X⟩

/-- A permutation of a set, as an automorphism of its net of functions. -/
def permutationIso (e : X ≃ X) : NetIso (constantNet X) (constantNet X) where
  hom _ := evaluate (fun k => SubsetNet.value (e k)) fun _ => isCoordinates_value.normal _
  bijective _ := by
    refine ⟨fun x y h => isCoordinates_value.ext fun k => ?_, fun y => ?_⟩
    · obtain ⟨k, rfl⟩ := e.surjective k
      exact (value_evaluate _ _ x k).symm.trans ((congrArg (SubsetNet.value k) h).trans
        (value_evaluate _ _ y k))
    · refine ⟨evaluate (fun k => SubsetNet.value (e.symm k))
        (fun _ => isCoordinates_value.normal _) y, isCoordinates_value.ext fun k => ?_⟩
      exact (value_evaluate _ _ _ k).trans ((value_evaluate _ _ y (e k)).trans
        (congrArg (fun j => SubsetNet.value j y) (e.symm_apply_apply k)))
  natural _ _ := rfl

/-- It carries a function to the permuted one. -/
theorem value_permutationIso (e : X ≃ X) (I : Interval) (x : (SubsetNet.alg X).Elements) (k : X) :
    SubsetNet.value k ((permutationIso e).hom I x) = SubsetNet.value (e k) x :=
  value_evaluate _ (fun _ => isCoordinates_value.normal _) x k

end FurtherNotions.ConformalNets

end
