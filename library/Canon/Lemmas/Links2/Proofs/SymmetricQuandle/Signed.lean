/-
The signed elements of a quandle and its symmetric double.
-/
import Canon.Lemmas.Quandle.SignedCocycle
import Canon.Published2.SymmetricQuandle.Basic

/-!
# The signed elements of a quandle

The proofs on colourings of diagrams use the quandle of the elements of a quandle with a sign and
the good involution that changes the sign.  Officially this is the symmetric double with its good
involution.

## Main results

* `Published2.Links.SymmetricQuandle.signedEquiv`,
  `Published2.Links.SymmetricQuandle.signedEquiv_act`: the quandles.
* `Published2.Links.SymmetricQuandle.signedEquiv_flipSign`: the good involutions.
-/

open Quandles
open Published2.SymmetricQuandle (Double)

namespace Published2.Links.SymmetricQuandle

/-- **Signed elements.**  For every set: the elements with a sign of the proofs are the official
pairs of an element and `1` or `-1`. -/
def signedEquiv (X : Type*) : Quandle.Signed X ≃ Double X where
  toFun x := ⟨x.colour, if x.positive then 1 else -1⟩
  invFun x := ⟨x.elt, x.sign = 1⟩
  left_inv x := Quandle.Signed.ext rfl (by cases h : x.positive <;> simp [h])
  right_inv x := Double.ext rfl (by
    rcases Int.units_eq_one_or x.sign with h | h <;> simp [h])

variable {X : Type*} [Quandle X]

/-- The equivalence is an isomorphism of the quandle of signed elements with the symmetric double,
for every quandle. -/
theorem signedEquiv_act (x y : Quandle.Signed X) :
    signedEquiv X (x ◃ y) = signedEquiv X x ◃ signedEquiv X y := by
  obtain ⟨x, _ | _⟩ := x <;> exact Double.ext (by simp [signedEquiv, Shelf.act]) rfl

/-- **The change of sign.**  For every quandle, the isomorphism carries the good involution of the
proofs to that of the symmetric double. -/
theorem signedEquiv_flipSign (x : Quandle.Signed X) :
    signedEquiv X (Quandle.Signed.flipSign.inv x) =
      Published2.SymmetricQuandle.flip X (signedEquiv X x) := by
  obtain ⟨x, _ | _⟩ := x <;> rfl

end Published2.Links.SymmetricQuandle
