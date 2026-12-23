import Canon.Lemmas.LieSuper.OspDim
import Canon.Published2.SuperForm.Blocks

/-!
# The blocks of an orthosymplectic matrix

The proofs count the dimension of `osp(m|2n)` with an isomorphism `LieSuperalgebraB.ospEquiv` given
by three blocks. It is the official one, `Published2.SuperForm.ospBlockEquiv`.

## Main results

* `Published2.Links.SuperForm.ospEquiv_eq`: the three blocks are equal.
-/

namespace Published2.Links.SuperForm

/-- The isomorphism of the proofs sends an orthosymplectic matrix to the same skew-symmetric matrix,
the same symmetric matrix and the same lower left block as the official one, over every field and in
all sizes. -/
theorem ospEquiv_eq (F : Type*) [Field F] (m n : ℕ) (X : LieSuperalgebraB.ospSubmodule F m n) :
    (LieSuperalgebraB.ospEquiv F m n X).1.1 = (SuperForm.ospBlockEquiv F m n X).1 ∧
      (LieSuperalgebraB.ospEquiv F m n X).1.2.1 = (SuperForm.ospBlockEquiv F m n X).2.1.1 ∧
      (LieSuperalgebraB.ospEquiv F m n X).2 = (SuperForm.ospBlockEquiv F m n X).2.2 :=
  ⟨rfl, rfl, rfl⟩

end Published2.Links.SuperForm
