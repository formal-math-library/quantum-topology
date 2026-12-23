/-
The excess of edge numbers at a corner is twice the official corner number.
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Totals
import Canon.Published2.Triangulation.CornerNumber

/-!
# Corner numbers

`Surface.cornerExcess side ν` is the sum of the weights `ν` of the two sides of a corner less that
of the third side of the triangle.  It is twice the official corner number.  The pair `(f, i + 1)`
of the first stands for the corner between the sides `i` and `i + 1` of the triangle `f`, which the
second takes at `f` and `i`.

## Main results

* `Published2.Links.Triangulation.cornerExcess_eq`: the two numbers at every corner.
-/

namespace Published2.Links.Triangulation

/-- **Corner numbers agree**: for all integer weights `ν` of the edges of triangles, the excess at
the corner between the sides `i` and `i + 1` of the triangle `f` is twice the official corner
number. -/
theorem cornerExcess_eq {F E : Type*} (side : F → Fin 3 → E) (ν : E → ℤ) (f : F) (i : Fin 3) :
    (Surface.cornerExcess side ν (f, i + 1) : ℚ) =
      2 * Published2.Triangulation.cornerNumber side ν f i := by
  have h : i + 1 + 2 = i := by revert i; decide
  have h' : i + 1 + 1 = i + 2 := by revert i; decide
  rw [Published2.Triangulation.cornerNumber, mul_div_cancel₀ _ two_ne_zero]
  refine congrArg Int.cast ?_
  show ν (side f (i + 1)) + ν (side f (i + 1 + 2)) - ν (side f (i + 1 + 1)) = _
  rw [h, h', add_comm (ν (side f i))]

end Published2.Links.Triangulation
