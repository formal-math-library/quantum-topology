import Canon.Lemmas.SharedLemmasB.Proofs.RootDatum
import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum
import Canon.Lemmas.Links.Proofs.QuantumGroup.GeneralizedCartanMatrix
import Canon.Lemmas.Links.Proofs.QuantumGroup.RootDatum
import Canon.Other.Proofs.QuantumGroup.CartanDatum.LieAlgebra

/-!
# Forgetting the symmetrisers of a Cartan datum

A Cartan datum is a generalised Cartan matrix with a choice of symmetrisers. For
`QuantumGroup.CartanDatum` the matrix is a field of the structure, and the root data of the Cartan
datum are by definition those of its matrix. For `Canon.CartanDatum` the matrix and the root data
without symmetrisers are made by separate operations. These operations give the same matrix and the
same root data.

## Main results

* `Published.Links.ForgetSymmetrizer.toGeneralizedCartanMatrix_toOther` and
  `Published.Links.ForgetSymmetrizer.cartanMatrix_toOther`: the matrix of a Cartan datum.
* `Published.Links.ForgetSymmetrizer.toGeneralized_ofMatrix`: the root data.
* `Published.Links.ForgetSymmetrizer.existsUnique_ofMatrix_eq`: every root datum of a Cartan datum
  on a lattice is one of its matrix.
-/

namespace Published.Links.ForgetSymmetrizer

open CartanDatum Module

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (C : QuantumGroup.CartanDatum I)

/-- **The Cartan matrix of a Cartan datum**: `Canon.CartanDatum.toGeneralizedCartanMatrix` gives
the matrix `QuantumGroup.CartanDatum.cartan`. Here Cartan data and generalised Cartan matrices are
translated by the bijections `cartanDatumEquiv` and `GeneralizedCartanMatrix.equiv`. -/
theorem toGeneralizedCartanMatrix_toOther :
    (GeneralizedCartanMatrix.equiv (cartanDatumEquiv C).toGeneralizedCartanMatrix).1 = C.cartan :=
  rfl

/-- **The Cartan matrix of a Cartan datum**: the matrix `Canon.CartanDatum.cartanMatrix` is the
matrix `QuantumGroup.CartanDatum.cartan`, under the bijection `cartanDatumEquiv` of Cartan data. -/
theorem cartanMatrix_toOther : (cartanDatumEquiv C).cartanMatrix = C.cartan :=
  rfl

/-- The matrix of a Cartan datum is a generalised Cartan matrix. -/
theorem isCartanMatrix_cartan : KacMoody.IsCartanMatrix C.cartan :=
  have h := (GeneralizedCartanMatrix.equiv (cartanDatumEquiv C).toGeneralizedCartanMatrix).2
  ⟨h.diag, h.nonpos, h.eq_zero_iff⟩

/-- **Forgetting the symmetrisers of a root datum**: a root datum `Matrix.RootDatum` of the matrix
of a Cartan datum gives a root datum of the Cartan datum (`RootDatum.ofMatrix`) and a root datum of
the matrix alone (`SharedLemmasB.toGeneralized`). The operation `Canon.RootDatum.toGeneralized` takes
the first to the second, so it does nothing to a `Matrix.RootDatum`. -/
theorem toGeneralized_ofMatrix [Free ℤ X] [Module.Finite ℤ X] (D : C.cartan.RootDatum X Y) :
    (RootDatum.ofMatrix C D).toGeneralized =
      SharedLemmasB.toGeneralized (isCartanMatrix_cartan C) D :=
  rfl

/-- Every root datum `Canon.RootDatum` of a Cartan datum on a lattice comes from exactly one
`Matrix.RootDatum` of its matrix on the lattice and its dual, with evaluation as the pairing. So
`toGeneralized_ofMatrix` describes `Canon.RootDatum.toGeneralized` on all root data. -/
theorem existsUnique_ofMatrix_eq [Free ℤ X] [Module.Finite ℤ X]
    (R : Canon.RootDatum (cartanDatumEquiv C) X) :
    ∃! D : C.cartan.RootDatum X (Dual ℤ X), D.pairing = .id ∧ RootDatum.ofMatrix C D = R := by
  have h : ∀ D : C.cartan.RootDatum X (Dual ℤ X), RootDatum.ofMatrix C D = R ↔
      SharedLemmasB.toGeneralized (isCartanMatrix_cartan C) D = R.toGeneralized := fun D => by
    rw [← toGeneralized_ofMatrix]
    refine ⟨congrArg _, fun h => ?_⟩
    cases R
    exact Canon.RootDatum.mk.injEq .. |>.mpr ⟨congrArg (·.root) h, congrArg (·.coroot) h⟩
  simp only [h]
  exact SharedLemmasB.existsUnique_toGeneralized_eq _ R.toGeneralized

end Published.Links.ForgetSymmetrizer
