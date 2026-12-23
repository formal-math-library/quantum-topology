import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.TwoDim.TrivialPhase

/-!
# Operators at one site of a quantum lattice

A matrix at a site `x` of a lattice gives the operator `Quantum.Lattice.singleSiteOp` of the volume
`{x}`. It is the tensor product `Quantum.Lattice.productOp` of one factor, and in a larger volume it
becomes the tensor product with the matrix at `x` and the identity at the other sites.

## Main results

* `Published.Links.SingleSiteOperator.singleSiteOp`: the two operators of the volume `{x}` agree.
* `Published.Links.SingleSiteOperator.includeOp_singleSiteOp`: they agree in every volume.
-/

namespace Published.Links.SingleSiteOperator

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- **Operators at one site.**  The operator `Quantum.Lattice.singleSiteOp` of a matrix `M` at the
site `x` is the tensor product `Quantum.Lattice.productOp` over the sites of `{x}` with the only
factor `M`. -/
theorem singleSiteOp (x : V) (M : Matrix (Fin n) (Fin n) ℂ) :
    Quantum.Lattice.singleSiteOp x M = productOp fun _ => M :=
  rfl

/-- In every volume `Λ` that contains the site `x`, the operator `Quantum.Lattice.singleSiteOp` of a
matrix `M` acts as the tensor product `Quantum.Lattice.productOp` with the factor `M` at `x` and the
identity at the other sites of `Λ`. -/
theorem includeOp_singleSiteOp {Λ : Finset V} {x : V} (hx : {x} ⊆ Λ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    includeOp hx (Quantum.Lattice.singleSiteOp x M) =
      productOp fun y : Λ => if (y : V) = x then M else 1 := by
  have h (y : ↥(Λ \ {x})) : (y : V) ≠ x := by simpa using (Finset.mem_sdiff.1 y.2).2
  rw [productOp_eq_mul hx Finset.sdiff_subset Finset.disjoint_sdiff
    (Finset.union_sdiff_of_subset hx)]
  simp only [h, if_false, productOp_one]
  rw [← includeHom_apply Finset.sdiff_subset, map_one, mul_one]
  exact congrArg (fun u => includeOp hx (productOp u))
    (funext fun y => (if_pos (Finset.mem_singleton.1 y.2)).symm)

end Published.Links.SingleSiteOperator
