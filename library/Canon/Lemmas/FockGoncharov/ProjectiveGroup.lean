/-
The group of real points of the adjoint group and Mathlib's projective general linear group.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin

/-!
# The projective general linear group over the reals

`FockGoncharov.RealPGL m` is a quotient of a topological group, and carries the quotient topology.
As a group it is Mathlib's projective general linear group `PGL(m, ℝ)`.

## Main results

* `FockGoncharov.exists_mulEquiv_projGenLinGroup`: the class of an invertible matrix in
  `RealPGL m` corresponds to its class in `PGL(m, ℝ)`.
-/

open scoped MatrixGroups

namespace FockGoncharov

/-- The group `RealPGL m` is Mathlib's **projective general linear group** `PGL(m, ℝ)`: the class
of an invertible matrix corresponds to its class. -/
theorem exists_mulEquiv_projGenLinGroup (m : ℕ) :
    ∃ e : RealPGL m ≃* PGL(m, ℝ), ∀ A : GL (Fin m) ℝ,
      e (QuotientGroup.mk A) = Matrix.ProjGenLinGroup.mk A :=
  ⟨MulEquiv.refl _, fun _ ↦ rfl⟩

end FockGoncharov
