/-
Linear maps on a free module divided by the span of a set of relators.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear maps on a module given by generators and relators

A module given by generators and relators receives a linear map from every family of values of
the generators whose linear extension vanishes on the relators.

## Main result

* `Finsupp.exists_linearMap_quotient_span`: the linear map on the quotient of a free module by
  the span of a set of relators, with the given values on the generators.
-/

namespace Finsupp

/-- Let `f` be a family of elements of a module, indexed by the generators of a free module, and
let `S` be a set of elements of the free module on which the linear extension of `f` vanishes.
Then there is a linear map on the quotient of the free module by the span of `S` which sends the
class of the generator `i` to `f i`. -/
theorem exists_linearMap_quotient_span {ι R N : Type*} [Ring R] [AddCommGroup N] [Module R N]
    (S : Set (ι →₀ R)) (f : ι → N) (h : ∀ x ∈ S, Finsupp.linearCombination R f x = 0) :
    ∃ g : ((ι →₀ R) ⧸ Submodule.span R S) →ₗ[R] N,
      ∀ i, g (Submodule.Quotient.mk (Finsupp.single i 1)) = f i := by
  refine ⟨(Submodule.span R S).liftQ (Finsupp.linearCombination R f) (Submodule.span_le.2 h),
    fun i => ?_⟩
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

end Finsupp
