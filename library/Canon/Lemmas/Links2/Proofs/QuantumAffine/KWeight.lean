import Canon.Lemmas.QuantumAffine.TensorCoproduct
import Canon.QuantumGroup.QuantumAffineRestriction

/-!
# The elements `K μ` of the root lattice

The proofs on quantum affine algebras attach to an element `μ` of the root lattice the product of
the powers of the `k_i` with the coordinates of `μ` as exponents. This is the image of the generator
`K μ` of the finite quantum group.

## Main results

* `Published2.Links.QuantumAffine.ofFinite_K`
-/

open QuantumGroup

namespace Published2.Links.QuantumAffine

/-- **The elements of the root lattice agree.** The generator `K μ` of the finite quantum group of
the root lattice becomes in the quantum affine algebra the monomial of `μ` in the `k_i`. -/
theorem ofFinite_K {I : Type} [Fintype I] (C : CartanDatum I) (q : ℂˣ) (μ : I → ℤ) :
    QuantumAffine.ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C)
      (Finsupp.equivFunOnFinite.symm μ)) = (QuantumAffine.kWeight C q μ : QuantumAffine C q) :=
  Uq.lift_K ..

end Published2.Links.QuantumAffine
