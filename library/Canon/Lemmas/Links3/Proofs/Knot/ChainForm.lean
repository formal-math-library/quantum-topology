import Canon.Lemmas.Knot.AlexanderOne.Chain.Walk
import Canon.Published3.Knot.LevineTristramMatrix

/-!
# The intersection form of chains

The proof that knots with trivial Alexander polynomial are slice counts the intersections of chains
over curves on a surface.  The curves have a linking matrix `W`, and there is one more label for the
steps of a chain that run over no curve.

## Main results

* `Published3.Links.ChainForm.chainForm_eq`: the form of the intersections is the negative of the
  official Levine–Tristram matrix of the transpose of `W`, with zeros at the additional label.
-/

namespace Published3.Links.ChainForm

open Knot.AlexanderOne.Chain

/-- The intersection form of chains is the negative of the official Levine–Tristram matrix of the
transposed linking matrix, with a row and a column of zeros added. -/
theorem chainForm_eq {ι : Type*} (W : Matrix ι ι ℤ) :
    chainForm W = Matrix.of fun x y =>
      x.elim 0 fun i => y.elim 0 fun j => -levineTristramMatrix W.transpose i j := by
  ext1 x y
  cases x <;> cases y <;>
    simp [chainForm, dummyExtend, levineTristramMatrix, add_comm]

end Published3.Links.ChainForm
