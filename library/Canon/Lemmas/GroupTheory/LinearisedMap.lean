import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The linear map induced by a homomorphism of free groups

* `FreeGroup.exponentVector`: the exponent sums of an element of a free group at all the
  generators.
* `FreeGroup.linMap`: the linear map of the free abelian groups induced by a homomorphism of free
  groups.
-/

noncomputable section

namespace FreeGroup

variable {X Y : Type*}

variable (Y) in
/-- The exponent sums of an element of a free group at all the generators. -/
def exponentVector : FreeGroup Y →* Multiplicative (Y →₀ ℤ) :=
  lift fun y => Multiplicative.ofAdd (Finsupp.single y (1 : ℤ))

/-- The linear map of the free abelian groups induced by a homomorphism of free groups. -/
def linMap (φ : FreeGroup X →* FreeGroup Y) : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => (exponentVector Y (φ (of x))).toAdd

end FreeGroup

end
