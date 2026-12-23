/-
The coloured Jones polynomials of the diagram of the unknot with one crossing.
-/
import Canon.LinkPoly.MultiColoredJones
import Canon.Lemmas.LinkPoly.ChebyshevFraming

/-!
# The diagram of the unknot with one crossing

For the colours `1` and `2` the coloured Jones polynomial of the diagram of the unknot with one
positive crossing is that of the round circle, `1` and `-[2]`.
-/

namespace Published3

open Diagram LaurentPolynomial LinkPoly

/-- The colour `1`. -/
theorem multiColoredJones_kinkCode_zero (o : (Example.kinkCode true).Orientation) :
    multiColoredJones (Example.kinkCode true) o (fun _ => 0) = 1 := by
  have h := multiBracket_kinkCode_chebyshevS_eq true 0
  unfold multiColoredJones
  rw [h]
  simp

/-- The colour `2`. -/
theorem multiColoredJones_kinkCode_one (o : (Example.kinkCode true).Orientation) :
    multiColoredJones (Example.kinkCode true) o (fun _ => 1) = -(T 2 + T (-2)) := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.card_component_kinkCode true)
  have h := multiBracket_kinkCode_chebyshevS_eq true 1
  unfold multiColoredJones
  rw [h, Fintype.prod_unique, PD.linking_kinkCode, val_neg_one_pow_mul_unit_T_pow_zpow]
  norm_num [Finset.sum_range_succ]

end Published3
