/-
The unnormalised coloured Jones function as a series in `θ` and `ħ`.
-/
import Canon.Lemmas.HomogeneousBraid.Boundary
import Canon.Lemmas.MelvinMorton.Unnormalized
import Canon.ColoredJones.KnotFunction

/-!
# The unnormalised coloured Jones function

If a series `W` in `θ` and `ħ`, even in `θ`, takes at `θ = n ħ`, `n ≥ 1`, the normalised coloured
Jones polynomials at `q = e ^ ħ`, then `W (e ^ (θ / 2) - e ^ (-θ / 2))` takes at every integer
`n` the value of `ColoredJones.wordFunction` at `t = e ^ (ħ / 4)`, times `e ^ (ħ/2) - e ^ (-ħ/2)`.

* `HomogeneousBraid.evalColour_mul_halfColour`: this identity.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open PowerSeries MelvinMorton

/-- The series of the unknot is `e ^ (θ / 2) - e ^ (-θ / 2)`. -/
theorem halfColour_eq_expHalfSub : halfColour = expHalfSub := by
  have h := rescale_halfColour 1
  rw [rescale_one, RingHom.id_apply, expUnit_neg] at h
  rw [h, expHalfSub_eq_expUnit_sub]

/-- The unit `T⁻¹` reverses the variable. -/
theorem eval₂_isUnit_T_neg_one (p : LaurentPolynomial ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ))
      (LaurentPolynomial.isUnit_T (-1)).unit p = LaurentPolynomial.invert p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [LaurentPolynomial.eval₂_C_mul_T, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, eq_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) a,
      eq_intCast (Int.castRingHom (LaurentPolynomial ℤ)) a]
    congr 1
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← LaurentPolynomial.T_add]
      congr 1
      ring
    | pred i ih =>
      have hinv : (((LaurentPolynomial.isUnit_T (-1)).unit⁻¹ : (LaurentPolynomial ℤ)ˣ) :
          LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := by
        apply Units.inv_eq_of_mul_eq_one_right
        rw [IsUnit.unit_spec, ← LaurentPolynomial.T_add]
        simp
      rw [zpow_sub_one, Units.val_mul, ih, hinv, ← LaurentPolynomial.T_add]
      congr 1
      ring

/-- **The unnormalised function as the value of a series.** -/
theorem evalColour_mul_halfColour {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    {W : PowerSeries (PowerSeries ℚ)} (hW : ∀ j, rescale (-1) (coeff j W) = coeff j W)
    (hJ : ∀ N : ℕ, 1 ≤ N →
      rescale (-1 / 4 : ℚ) (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) =
        evalColour N W) (n : ℤ) :
    evalColour n (W * PowerSeries.C halfColour) =
      expHalfSub * LaurentPolynomial.expExpansion (1 / 4)
        (ColoredJones.wordFunction ℤ (m + 1) w n) := by
  have hpos : ∀ N : ℕ, 1 ≤ N → evalColour (N : ℚ) (W * PowerSeries.C halfColour) =
      expHalfSub * LaurentPolynomial.expExpansion (1 / 4)
        (LaurentPolynomial.invert (ColoredJones.unnormalized N (m + 1) w)) := by
    intro N hN
    have hneg : rescale (-1 : ℚ) expHalfSub = -expHalfSub := by
      rw [← halfColour_eq_expHalfSub, rescale_halfColour, neg_div, neg_neg,
        show halfColour = rescale 1 halfColour by rw [rescale_one, RingHom.id_apply],
        rescale_halfColour]
      ring
    have hq := congrArg (rescale (-1 : ℚ)) (expHalfSub_mul_expExpansion_qInt (N : ℤ))
    rw [map_mul, hneg, LaurentPolynomial.rescale_expExpansion, Int.cast_natCast,
      rescale_rescale, show (N : ℚ) * -1 = -1 * N by ring, ← rescale_rescale, hneg, map_neg,
      neg_mul, neg_inj] at hq
    rw [ColoredJones.unnormalized_succ N m w,
      LaurentPolynomial.expExpansion_invert_eq, map_mul, map_mul,
      show -(1 / 4 : ℚ) = -1 * (1 / 4) by ring, ← mul_assoc, hq, evalColour_C,
      ← hJ N hN, LaurentPolynomial.rescale_expSubst, halfColour_eq_expHalfSub, mul_comm,
      show (-1 / 4 : ℚ) = -1 * (1 / 4) by ring]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨N, hN, rfl⟩ : ∃ N : ℕ, 1 ≤ N ∧ n = -(N : ℤ) := ⟨n.natAbs, by omega, by omega⟩
    rw [Int.cast_neg, Int.cast_natCast, evalColour_neg_mul_halfColour hW, hpos N hN,
      ColoredJones.wordFunction, Int.sign_eq_neg_one_of_neg hn, neg_smul, one_smul, map_neg,
      Int.natAbs_neg, Int.natAbs_natCast, eval₂_isUnit_T_neg_one, mul_neg]
  · rw [map_mul, evalColour_C, Int.cast_zero, rescale_halfColour]
    simp [ColoredJones.wordFunction]
  · obtain ⟨N, hN, rfl⟩ : ∃ N : ℕ, 1 ≤ N ∧ n = (N : ℤ) := ⟨n.natAbs, by omega, by omega⟩
    rw [Int.cast_natCast, hpos N hN, ColoredJones.wordFunction, Int.sign_eq_one_of_pos hn,
      one_smul, Int.natAbs_natCast, eval₂_isUnit_T_neg_one]

end HomogeneousBraid
