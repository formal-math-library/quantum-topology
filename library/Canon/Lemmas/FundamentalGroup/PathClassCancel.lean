/-
Cancelling a homotopy class of paths against its reverse.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Cancelling a path class against its reverse

Two rules of calculation with homotopy classes of paths: a class followed by its reverse, or the
reverse followed by the class, cancels on the left of a composite.
-/

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X]

/-- A path class followed by its reverse cancels on the left of a composite. -/
theorem trans_symm_trans {x y z : X} (P : Path.Homotopic.Quotient x y)
    (Q : Path.Homotopic.Quotient x z) : P.trans (P.symm.trans Q) = Q := by
  rw [← trans_assoc, trans_symm, refl_trans]

/-- The reverse of a path class followed by the class cancels on the left of a composite. -/
theorem symm_trans_trans {x y z : X} (P : Path.Homotopic.Quotient x y)
    (Q : Path.Homotopic.Quotient y z) : P.symm.trans (P.trans Q) = Q := by
  rw [← trans_assoc, symm_trans, refl_trans]

end Path.Homotopic.Quotient
