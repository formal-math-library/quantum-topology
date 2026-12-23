import Canon.Lemmas.Links.Proofs.QuantumGroup.PBWMonomial

/-!
# Ordered products of divided powers of root vectors

`QuantumGroup.LusztigAlgebraB.rootVectorProd` is the product, in the order of a word, of the divided
powers of the root vectors of Lusztig's operators `T'_{i,-1}`.  The anti-involution of the quantized
enveloping algebra that fixes the `E_i` and `F_i` carries the monomial
`QuantumGroup.Uq.posDividedMonomial` of the word to it.  For a longest word it is also the monomial
of the opposite word (`Published.Links.PBWMonomial.rootVectorProd_eq`).

## Main results

* `Published.Links.PbwProduct.rootVectorProd_eq`.
-/

open _root_.QuantumGroup

namespace Published.Links.PbwProduct

/-- **Products of divided powers of root vectors.** For every word and all exponents, the product
`QuantumGroup.LusztigAlgebraB.rootVectorProd` is the image of the monomial
`QuantumGroup.Uq.posDividedMonomial` over `ℚ(q)` at the parameter `q⁻¹` under the anti-involution
that fixes the `E_i` and `F_i` and inverts the `K_μ`. -/
theorem rootVectorProd_eq {I : Type*} [DecidableEq I] (C : CartanDatum I) (w : List I)
    (c : Fin w.length → ℕ) :
    LusztigAlgebraB.rootVectorProd C w c =
      Uq.sigma (RatFunc ℚ) LusztigFree.vParameter (RootDatum.rootLattice C)
        (Uq.posDividedMonomial (RatFunc ℚ) LusztigFree.vParameter C w c) :=
  Uq.prod_dividedPower_rootVectorInv_eq_sigma LusztigAlgebraB.inv_mk0_X_pow_ne_one w c

end Published.Links.PbwProduct
