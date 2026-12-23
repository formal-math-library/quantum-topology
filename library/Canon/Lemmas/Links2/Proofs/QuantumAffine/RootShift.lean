/-
The characters of the root lattice and the lowered weights of the Borel algebra.
-/
import Canon.Lemmas.Links2.Proofs.QuantumAffine.BorelWeight

/-!
# Characters of the root lattice

The proofs on category `O` write `QuantumGroup.QuantumAffine.CategoryO.rootShift C q μ` for the
character of an element `μ` of the root lattice. It is the official weight of the fundamental
coordinates of `μ`. The weights `QuantumGroup.QuantumAffine.CategoryO.lowerWeight C q ω β` are those
below `ω` in the official order.

## Main results

* `Published2.Links.BorelWeight.rootShift_eq`
* `Published2.Links.BorelWeight.isBelow_iff_exists_lowerWeight`
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.BorelWeight

variable {I : Type} [Fintype I] (C : CartanDatum I) (q : ℂˣ)

/-- **Characters of the root lattice.** The character of an element `μ` of the root lattice is the
official weight of its fundamental coordinates. -/
theorem rootShift_eq (μ : I → ℤ) :
    CategoryO.rootShift C q μ = Borel.weightCharacter C q (C.cartan.mulVec μ) := by
  funext i
  rw [CategoryO.rootShift, Borel.weightCharacter, C.toWeight_apply]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)

/-- **Lowered weights.** The weights `ω` lowered by sums of simple roots are the weights below `ω`
in the official order. -/
theorem isBelow_iff_exists_lowerWeight (ω ω' : I → ℂˣ) :
    BorelWeight.IsBelow C q ω' ω ↔ ∃ β : I → ℕ, ω' = CategoryO.lowerWeight C q ω β :=
  (isAbove_iff_isBelow C q ω' ω).symm

end Published2.Links.BorelWeight
