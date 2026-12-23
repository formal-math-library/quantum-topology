import Canon.Other.Proofs.KnotPolynomial.SeifertForm
import Canon.Published3.Knot.SeifertMatrixInvariants

/-!
# The quadratic form modulo two of a Seifert matrix

The form `Canon.SeifertForm.mod2Form`, which proofs on the Arf invariant use, is the official form
`Published3.seifertModTwoForm`, for every square integer matrix.
-/

namespace Published3.Links

/-- **The two quadratic forms modulo two of a Seifert matrix are equal.** -/
theorem mod2Form_eq_seifertModTwoForm {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    Canon.SeifertForm.mod2Form V = seifertModTwoForm V :=
  rfl

end Published3.Links
