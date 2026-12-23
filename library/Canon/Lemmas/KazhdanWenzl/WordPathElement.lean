import Canon.Lemmas.Hecke.Seminormal.PathElement
import Canon.Lemmas.KazhdanWenzl.WordComodule

/-!
# Path elements acting on the comodules of words

The Hecke algebra that acts on the comodule of words of `O_q(SL_n)` has the parameter `q ^ 2`,
written with the square of the element `q` of the field. This file restates the path elements
`HeckeAlgebraB.ContentRep.stdElt (q ^ 2) n m S` of the standard tableaux and the Jucys–Murphy
elements in this form, so that the action on words applies to them without a change of
parameters.

* `QuantumGroup.OqSL.pathElt q n m S`: the element of the standard tableau `S`.
* `QuantumGroup.OqSL.pathJm q m j`: the `j`-th Jucys–Murphy element.
* `QuantumGroup.OqSL.pathIdem q n m S`: the endomorphism of the comodule of words given by the
  element of `S`.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial CategoryTheory

namespace QuantumGroup

namespace OqSL

variable {k : Type*} [Field k] (q : kˣ)

/-- The `j`-th Jucys–Murphy element of the Hecke algebra with parameter `q ^ 2` on `m`
strands. -/
noncomputable def pathJm (m j : ℕ) : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m :=
  jm (q ^ 2) m j

/-- The element of a standard tableau in the Hecke algebra with parameter `q ^ 2`, for `n`
rows. -/
noncomputable def pathElt (n m : ℕ) (S : Std m) :
    HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m :=
  stdElt (q ^ 2) n m S

@[simp]
theorem pathElt_zero (n : ℕ) (S : Std 0) : pathElt q n 0 S = 1 :=
  rfl

/-- The element of a standard tableau is the element of its truncation times the Lagrange
polynomial of the content of its last cell at the last Jucys–Murphy element. -/
theorem pathElt_succ (n : ℕ) {m : ℕ} (S : Std (m + 1)) :
    pathElt q n (m + 1) S =
      incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m) (pathElt q n m S.trunc) *
        aeval (pathJm q (m + 1) m)
          (lagPoly (q ^ 2) n S.trunc.shape (S.content (Fin.last m))) :=
  rfl

/-- The endomorphism of the comodule of words given by the element of a standard tableau. -/
noncomputable def pathIdem (n m : ℕ) (S : Std m) : End (wordComodule q n m) :=
  heckeEnd q n m (pathElt q n m S)

end OqSL

end QuantumGroup
