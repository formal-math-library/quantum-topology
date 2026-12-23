/-
The Drinfeld element of the small quantum group of sl₂.
-/
import Canon.Hopf.Quasitriangular
import Canon.Models.QuantumSl2.SmallDrinfeld

/-!
# The Drinfeld element of the small quantum group

The proofs about the small quantum group of `sl₂` write out the Drinfeld element of its R-matrix.
It is the official one.

## Main result

* `Published2.Links.QuantumSl2.drinfeldU_eq`
-/

open TensorProduct

namespace Published2.Links.QuantumSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

/-- **The Drinfeld element** of the R-matrix of the small quantum group is the official one. -/
theorem drinfeldU_eq [UqSl2.IsSmallRoot q ℓ] :
    UqSl2.drinfeldU q ℓ = Hopf.drinfeldElement k (UqSl2.rMatrix q ℓ) := by
  rw [UqSl2.drinfeldU, Hopf.drinfeldElement, LinearMap.lTensor, TensorProduct.map_comm]

end Published2.Links.QuantumSl2
