/-
A braid whose closure has no A-adequate diagram.
-/
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Adequate
import Canon.LinkPoly.Jones
import Canon.LinkPoly.MultiBracket
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.StateTable
import Canon.Lemmas.LinkPoly.ColoredJonesDegree
import Canon.Lemmas.LinkPoly.CurlFactor
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.UnnormalizedJonesInvariance

/-!
# A braid closure without an `A`-adequate diagram

The Kauffman bracket of the closure of `σ₂ σ₁ σ₂⁻² σ₁ σ₂` has highest coefficient `-2`, while
that of an `A`-adequate diagram is `1` or `-1`, and the bracket of a link is determined up to a
sign and a power of `A`.  The same diagram is `B`-adequate.
-/

namespace Knot

namespace InadequateBraid

open scoped Manifold

open Diagram LinkPoly LaurentPolynomial Diagram.StateTable

/-- The braid `σ₂ σ₁ σ₂⁻¹ σ₂⁻¹ σ₁ σ₂` on three strands. -/
def inadequateWord : List (Fin (3 - 1) × Bool) :=
  [(1, true), (0, true), (1, false), (1, false), (0, true), (1, true)]

/-- The Kauffman bracket of the closure of the sample braid. -/
theorem kauffmanBracket_inadequateWord :
    kauffmanBracket (Braid.closureDiagram inadequateWord) =
      -T (-12) - T (-8) - T (-4) - 1 - 2 * T 4 - 2 * T 8 := by
  have hl : (Braid.closureDiagram inadequateWord).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0] := by
    decide +kernel
  unfold kauffmanBracket bracketAt
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -30) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The closure of the sample braid is a `B`-adequate diagram. -/
theorem isBAdequate_inadequateWord : (Braid.closureDiagram inadequateWord).IsBAdequate := by
  decide +kernel

/-- The Jones polynomial times `δ`, at `t ^ (1 / 2) = A ^ (-2)`, from the Kauffman bracket. -/
theorem delta_mul_jones (D : PD) (o : D.Orientation) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * kauffmanBracket D :=
  delta_mul_eval₂_jonesSum D o h

/-- A diagram of a link that the closure of the sample braid represents is not `A`-adequate. -/
theorem not_isAAdequate_of_isDiagramOf_inadequateWord {k : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {o' : (Braid.closureDiagram inadequateWord).Orientation} {P : Diagram.PD} {o : P.Orientation}
    (hL : (Braid.closureDiagram inadequateWord).IsDiagramOf o' L) (hP : P.IsDiagramOf o L) :
    ¬ P.IsAAdequate := by
  intro hA
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (eq_zero_of_isDiagramOf hL).1 (by decide)
    · exact hk
  have h1 := delta_mul_jones P o (pos_of_isDiagramOf hP hk)
  have h2 := delta_mul_jones _ o'
    (pos_of_isDiagramOf hL hk)
  rw [jones_eq_of_isDiagramOf hP hL, h2, kauffmanBracket_inadequateWord] at h1
  generalize (Braid.closureDiagram inadequateWord).writhe o' = w at h1
  generalize P.writhe o = w' at h1
  have hc : (-T (-12) - T (-8) - T (-4) - 1 - 2 * T 4 - 2 * T 8 : ℤ[T;T⁻¹]).coeff 8 = -2 ∧
      ∀ k : ℤ, 8 < k →
        (-T (-12) - T (-8) - T (-4) - 1 - 2 * T 4 - 2 * T 8 : ℤ[T;T⁻¹]).coeff k = 0 := by
    have e : (-T (-12) - T (-8) - T (-4) - 1 - 2 * T 4 - 2 * T 8 : ℤ[T;T⁻¹]) =
        LaurentPolynomial.C (-1 : ℤ) * T (-12) * 1 + LaurentPolynomial.C (-1 : ℤ) * T (-8) * 1 +
          LaurentPolynomial.C (-1 : ℤ) * T (-4) * 1 + LaurentPolynomial.C (-1 : ℤ) * T 0 * 1 +
          LaurentPolynomial.C (-2 : ℤ) * T 4 * 1 + LaurentPolynomial.C (-2 : ℤ) * T 8 * 1 := by
      simp only [map_neg, map_one, map_ofNat, T_zero]
      ring
    refine ⟨?_, fun k hk => ?_⟩ <;> rw [e]
    all_goals simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T_mul]
    all_goals simp only [← T_zero, T_apply]
    · norm_num
    · iterate 6 rw [if_neg (by omega)]
      norm_num
  have hpow : ∀ (n : ℕ) (e : ℤ) (f : ℤ[T;T⁻¹]) (j : ℤ),
      ((-1) ^ n * T e * f).coeff j = (-1) ^ n * f.coeff (j - e) := by
    intro n e f j
    rw [show ((-1) ^ n : ℤ[T;T⁻¹]) = LaurentPolynomial.C ((-1) ^ n : ℤ) by simp,
      coeff_C_mul_T_mul]
  have hj : ∀ j : ℤ, ((-1) ^ w.natAbs : ℤ) *
      (-T (-12) - T (-8) - T (-4) - 1 - 2 * T 4 - 2 * T 8 : ℤ[T;T⁻¹]).coeff (j - -3 * w) =
      (-1) ^ w'.natAbs * (kauffmanBracket P).coeff (j - -3 * w') := fun j => by
    rw [← hpow, ← hpow, h1]
  have htop := PD.coeff_kauffmanBracket_top P ((PD.isAAdequate_iff_dartCircle_ne P).mp hA)
  have habove : ∀ j : ℤ, (P.numCrossings : ℤ) + 2 * (P.numCircles (fun _ => false) : ℤ) < j →
      (kauffmanBracket P).coeff j = 0 := by
    intro j hj
    have := coeff_multiBracket_chebyshevS_eq_zero_of_top_lt P 1 j (by push_cast; linarith)
    have e : multiBracket P (fun _ => (Polynomial.X : Polynomial ℤ[T;T⁻¹])) = kauffmanBracket P :=
      (sum_piFinset_prod_coeff_mul_bracketAt_cable_X _ P).trans
        (kauffmanBracket_eq_of_iso P.cable_one_iso)
    rwa [Nat.cast_one, Polynomial.Chebyshev.S_one, e] at this
  generalize (P.numCrossings : ℤ) + 2 * (P.numCircles (fun _ => false) : ℤ) = M at htop habove
  have e1 := hj (M + -3 * w')
  rw [add_sub_cancel_right, htop] at e1
  have e2 := hj (8 + -3 * w)
  rw [add_sub_cancel_right, hc.1] at e2
  have hne : ((-1) ^ w.natAbs : ℤ) ≠ 0 := pow_ne_zero _ (by decide)
  have hne' : ((-1) ^ w'.natAbs : ℤ) ≠ 0 := pow_ne_zero _ (by decide)
  rcases lt_trichotomy (M + -3 * w' - -3 * w) 8 with hlt | heq | hgt
  · rw [habove _ (by omega), mul_zero] at e2
    simp [hne] at e2
  · rw [heq, hc.1] at e1
    rcases neg_one_pow_eq_or ℤ w.natAbs with s | s <;>
      rcases neg_one_pow_eq_or ℤ w'.natAbs with s' | s' <;>
        rcases neg_one_pow_eq_or ℤ (P.numCircles fun _ => false) with t | t <;>
          rw [s, s', t] at e1 <;> norm_num at e1
  · rw [hc.2 _ hgt, mul_zero] at e1
    simp [hne'] at e1

end InadequateBraid

end Knot
