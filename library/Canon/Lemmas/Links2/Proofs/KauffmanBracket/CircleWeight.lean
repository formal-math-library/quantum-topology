import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.KirbyShell
import Canon.Published2.KauffmanBracket.UnknotValue

/-!
# The weight of a colour of a trivial circle

`Canon.ProductToSum.circleWeight` weighs the colours of a trivial circle in a filled shell. It is
the value of the coloured unknot in the Kauffman bracket.

## Main results

* `Published2.Links.KauffmanBracket.circleWeight_eq_colouredUnknotValue`
-/

namespace Published2.Links.KauffmanBracket

/-- **Coloured circles.** For every unit `A` of a commutative ring and every integer `j` the weight
of the colour `j` of a trivial circle is the value in the Kauffman bracket of the unknot with
framing zero and colour `j`. -/
theorem circleWeight_eq_colouredUnknotValue {R : Type*} [CommRing R] (A : Rˣ) (j : ℤ) :
    Canon.ProductToSum.circleWeight A j = Published2.KauffmanBracket.colouredUnknotValue A j := by
  have h : A ^ (-2 : ℤ) = (A⁻¹) ^ 2 := by rw [zpow_neg, inv_pow]; rfl
  rw [Canon.ProductToSum.circleWeight, h]
  rfl

end Published2.Links.KauffmanBracket
