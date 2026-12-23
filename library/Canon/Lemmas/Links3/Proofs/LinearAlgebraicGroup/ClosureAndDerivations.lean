/-
The Zariski closures and the invariant derivations of the proofs on linear algebraic groups.
-/
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure
import Canon.Lemmas.LinearAlgebraicGroup.JordanParts
import Canon.Published3.LinearAlgebraicGroup.LeftInvariantDerivation
import Canon.Published3.LinearAlgebraicGroup.ZariskiClosure

/-!
# Zariski closures and invariant derivations

The closure of a group of complex matrices in the Zariski topology is a group, so it is the smallest
closed subgroup that contains the given one.  The derivation of the regular functions that belongs
to a matrix is the left invariant one.

## Main results

* `Published3.Links.LinearAlgebraicGroup.zariskiClosure_eq`
* `Published3.Links.LinearAlgebraicGroup.rightDeriv_eq`
-/

namespace Published3.Links.LinearAlgebraicGroup

open _root_.LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The topological closure of a group of matrices is the smallest closed subgroup around it. -/
theorem zariskiClosure_eq (H : Subgroup (Matrix.GeneralLinearGroup n ℂ)) :
    _root_.LinearAlgebraicGroup.zariskiClosure H =
      Published3.LinearAlgebraicGroup.zariskiClosure H := by
  let _ := zariskiTopology n ℂ
  refine le_antisymm (le_sInf fun K hK => closure_minimal hK.2 hK.1) (sInf_le ⟨?_, subset_closure⟩)
  exact isClosed_closure

/-- The derivation of a matrix is the left invariant one. -/
theorem rightDeriv_eq (X : Matrix n n ℂ) :
    rightDeriv X =
      (Published3.LinearAlgebraicGroup.leftInvariantDerivation X : Module.End ℂ _) := rfl

end Published3.Links.LinearAlgebraicGroup
