/-
The partial order on the weights of the Borel algebra.
-/
import Canon.Lemmas.QuantumAffine.CategoryO.Multiplicity
import Canon.Published2.BorelWeight
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-!
# The partial order on the weights of the Borel algebra

The proofs on category `O` say that a weight `χ` lies above a weight `ω`,
`QuantumGroup.QuantumAffine.CategoryO.IsAbove C q ω χ`, if `ω` is `χ` lowered by simple roots. This
is the official order `Published2.BorelWeight.IsBelow C q ω χ` of the weights.

## Main result

* `Published2.Links.BorelWeight.isAbove_iff_isBelow`
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.BorelWeight

variable {I : Type} [Fintype I] (C : CartanDatum I) (q : ℂˣ)

/-- **The order of the weights.** For every Cartan datum and every `q`, a weight `χ` lies above the
weight `ω` in the proofs exactly when `ω` is below `χ` in the official order. -/
theorem isAbove_iff_isBelow (ω χ : I → ℂˣ) :
    CategoryO.IsAbove C q ω χ ↔ BorelWeight.IsBelow C q ω χ := by
  rw [BorelWeight.IsBelow, Submonoid.mem_closure_range_iff_of_fintype]
  refine exists_congr fun β => ?_
  simp only [CategoryO.lowerWeight_eq_prod, div_eq_iff_eq_mul', inv_pow]

end Published2.Links.BorelWeight
