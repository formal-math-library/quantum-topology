/-
The sign exponent of a coloured foam with exact halves.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition

/-!
# The sign exponent with exact halves

* `GlFoam.Colouring.cast_sign`
-/

namespace GlFoam.Colouring

variable {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}

/-- **The sign exponent of a closed foam**, as a rational number, is the sum of the pigments,
counted from `1`, times the exact halves of the Euler characteristics of their monochrome surfaces
and of the numbers of positive circles. -/
theorem cast_sign (hF : F.IsClosed) (c : Colouring N F) :
    (c.sign : ℚ) = ∑ i : Fin N, ((i : ℚ) + 1) * (eulerChar F.vertex (c.monochrome i) / 2) +
      ∑ p : Fin N × Fin N with p.1 < p.2, (c.positiveCircleCount p.1 p.2 : ℚ) := by
  rw [sign]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_div (even_iff_two_dvd.1 (c.even_eulerChar_monochrome hF i)) (by norm_num)]
  norm_num

end GlFoam.Colouring
