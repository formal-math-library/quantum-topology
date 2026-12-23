import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Coaction
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.FrobeniusKernel
import Canon.Published3.AlgebraicGroup.NaturalComodule

/-!
# The natural representation of a Frobenius kernel of the general linear group

The proofs keep this representation as the generic matrix over the coordinate algebra, which is the
matrix of the official comodule.

## Main results

* `Published3.Links.NaturalComodule.coact_single`: the coaction on the basis vectors.
-/

open TensorProduct

namespace Published3.Links.NaturalComodule

open GarsideBaxter.FiniteGeneration.GeneralLinear FrobeniusKernel

universe u

variable (k : Type u) [Field k] (n : Type) [DecidableEq n] [Fintype n] (p r : ℕ) [CharP k p]
  [Fact p.Prime]

/-- **The natural representation.**  Under the isomorphism of the coordinate algebras the matrix of
the official comodule is the matrix of the proofs: the basis vector `e j` goes to
`∑ i, e i ⊗ g i j`. -/
theorem coact_single (j : n) :
    (coordinateEquiv k n p r).toLinearEquiv.toLinearMap.lTensor (n → k)
      ((GLFrobeniusKernel.naturalComodule k n p r).coact (Pi.single j 1)) =
        ∑ i, Pi.single i 1 ⊗ₜ[k] (coaction k n p r).matrix i j := by
  rw [GLFrobeniusKernel.naturalComodule, Fintype.linearCombination_apply_single, one_smul, map_sum]
  exact Finset.sum_congr rfl fun i _ => (LinearMap.lTensor_tmul _ _ _ _).trans
    (congrArg (Pi.single i 1 ⊗ₜ[k] ·) (coordinateEquiv_entry k n p r i j))

end Published3.Links.NaturalComodule
