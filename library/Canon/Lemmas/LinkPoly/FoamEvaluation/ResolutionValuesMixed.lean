/-
The values of the resolutions of two crossing circles of colours 1 and 2 for gl_3.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionValues

/-!
# Two circles of colours `1` and `2` for `gl_3`

The four webs that resolve two circles of these colours which cross twice, each evaluated from
the colours of its runs.

* `GlFoam.ResolutionValues.pair_mixed_three`, with the rung at neither crossing, and its three
  companions.
-/

namespace GlFoam

namespace ResolutionValues

open Witness DrawnDiagram LaurentPolynomial ResolutionPieces IntegerWebs

variable {l : Bool}

/-- The value of the resolution with the rung at neither crossing. -/
theorem pair_mixed_three (r : (twoCircles l 1 2 one_pos two_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![0, 0]) :
    ((twoCircles l 1 2 one_pos two_pos).resolution r).moyEvaluation 3 =
      ([-4, -2, -2, -2, 0, 0, 0, 0, 2, 2, 2, 4].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 3), .inr (0, 4), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2),
        .inr (1, 3), .inr (1, 5), .inr (1, 6), .inr (1, 7)] : Fin 20 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![11, 19, 1, 12, 3, 18, 2, 5, 8, 9, 10, 9, 8, 4, 0, 13, 14, 17, 18, 19] 5
    (![0, 1, 1, 2, 2, 3, 1, 3, 2, 0, 4, 0, 2, 2, 0, 2, 0, 5, 3, 1] : Fin 20 → Fin 6)
    ![1, 1, 2, 2, 1, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The value of the resolution with the rung at the first crossing. -/
theorem pair_mixed_three_first (r : (twoCircles l 1 2 one_pos two_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![1, 0]) :
    ((twoCircles l 1 2 one_pos two_pos).resolution r).moyEvaluation 3 =
      ([-3, -1, -1, 1, 1, 3].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 4), .inr (0, 5), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2),
        .inr (1, 3), .inr (1, 5), .inr (1, 6), .inr (1, 7)] : Fin 20 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![11, 19, 1, 12, 3, 18, 2, 5, 8, 7, 10, 10, 12, 4, 0, 13, 14, 17, 18, 19] 4
    (![0, 1, 1, 2, 2, 3, 1, 3, 0, 3, 0, 0, 2, 2, 0, 2, 0, 4, 3, 1] : Fin 20 → Fin 5)
    ![1, 1, 2, 2, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The value of the resolution with the rung at the second crossing. -/
theorem pair_mixed_three_second (r : (twoCircles l 1 2 one_pos two_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![0, 1]) :
    ((twoCircles l 1 2 one_pos two_pos).resolution r).moyEvaluation 3 =
      ([-3, -1, -1, 1, 1, 3].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 3), .inr (0, 4), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2),
        .inr (1, 4), .inr (1, 5), .inr (1, 6), .inr (1, 7)] : Fin 20 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![11, 19, 1, 12, 3, 18, 2, 5, 8, 9, 10, 9, 8, 4, 0, 15, 14, 17, 17, 19] 4
    (![0, 1, 1, 2, 2, 3, 1, 3, 2, 0, 4, 0, 2, 2, 0, 0, 0, 3, 3, 1] : Fin 20 → Fin 5)
    ![1, 1, 2, 2, 1] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The value of the resolution with the rung at both crossings. -/
theorem pair_mixed_three_both (r : (twoCircles l 1 2 one_pos two_pos).State)
    (hr : (fun c => (r c : ℕ)) = ![1, 1]) :
    ((twoCircles l 1 2 one_pos two_pos).resolution r).moyEvaluation 3 =
      ([-4, -2, -2, 0, 0, 0, 2, 2, 4].map T).sum :=
  pair_value r _ hr
    (![.inl 1, .inl 3, .inl 4, .inl 6, .inl 7, .inl 9, .inr (0, 0), .inr (0, 1), .inr (0, 2),
        .inr (0, 4), .inr (0, 5), .inr (0, 6), .inr (0, 7), .inr (1, 0), .inr (1, 1), .inr (1, 2),
        .inr (1, 4), .inr (1, 5), .inr (1, 6), .inr (1, 7)] : Fin 20 → Fin 10 ⊕ Fin 2 × Fin 8)
    ![11, 19, 1, 12, 3, 18, 2, 5, 8, 7, 10, 10, 12, 4, 0, 15, 14, 17, 17, 19] 4
    (![0, 1, 1, 2, 2, 3, 1, 3, 0, 3, 0, 0, 2, 2, 0, 0, 0, 3, 3, 1] : Fin 20 → Fin 4)
    ![1, 1, 2, 2] _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ResolutionValues

end GlFoam
