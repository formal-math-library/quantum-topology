import Canon.Lemmas.Lescop.ArcSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The sum over paths of the Borromean word

The sum at the top of the word `(σ₀⁻¹ σ₁)³` on three strands is the product of the `x - x⁻¹` over
the colours of the three strands, times that of the last one.

## Main results

* `Lescop.topSum_borromeanWord`
-/

open Braid Matrix

namespace Lescop

variable {R : Type*} [CommRing R]

/-- The word `(σ₀⁻¹ σ₁)³` on three strands. -/
def borromeanWord : List (Fin (2 + 1 - 1) × Bool) :=
  [(0, false), (1, true), (0, false), (1, true), (0, false), (1, true)]

/-- A product with the matrix of the letter `σ₀⁻¹`. -/
theorem mul_gapLetter_zero (X : Matrix (Fin (2 + 2)) (Fin (2 + 2)) R)
    (T : Fin (2 + 1) → Rˣ) (g c : Fin (2 + 2)) :
    (X * gapLetter (n := 2) (0, false) T) g c = if c = 1 then
      (T 0 : R) * X g 0 - (T 0 : R) * T 1 * X g 1 + (T 1 : R) * X g 2 else X g c := by
  by_cases hc : c = 1
  · subst hc
    refine (mul_gapLetter_mid X (0, false) T g).trans ?_
    simp [cornerWeight, aboveUnit, cornerGap, midGap, Burau.lo, Burau.hi,
      show (3 : ZMod 4) ≠ 1 from by decide, show (1 : ZMod 4) ≠ 3 from by decide,
      show (3 : ZMod 4) ≠ 0 from by decide,
      show (3 : ZMod 4) ≠ 2 from by decide, show (1 : ZMod 4) ≠ 0 from by decide]
    linear_combination (T 1 : R) * X g 2 * (T 0).mul_inv
  · rw [if_neg hc]
    exact mul_gapLetter_of_ne X (0, false) T hc g

/-- A product with the matrix of the letter `σ₁`. -/
theorem mul_gapLetter_one (X : Matrix (Fin (2 + 2)) (Fin (2 + 2)) R)
    (T : Fin (2 + 1) → Rˣ) (g c : Fin (2 + 2)) :
    (X * gapLetter (n := 2) (1, true) T) g c = if c = 2 then
      ((T 1)⁻¹ : Rˣ) * X g 1 - ((T 1)⁻¹ : Rˣ) * ((T 2)⁻¹ : Rˣ) * X g 2 +
        ((T 2)⁻¹ : Rˣ) * X g 3 else X g c := by
  by_cases hc : c = 2
  · subst hc
    refine (mul_gapLetter_mid X (1, true) T g).trans ?_
    simp [cornerWeight, aboveUnit, cornerGap, midGap, Burau.lo, Burau.hi,
      show (3 : ZMod 4) ≠ 1 from by decide, show (1 : ZMod 4) ≠ 3 from by decide,
      show (3 : ZMod 4) ≠ 0 from by decide,
      show (3 : ZMod 4) ≠ 2 from by decide, show (1 : ZMod 4) ≠ 0 from by decide]
    linear_combination ((T 1)⁻¹ : Rˣ) * X g 1 * (T 2).inv_mul
  · rw [if_neg hc]
    exact mul_gapLetter_of_ne X (1, true) T hc g

/-- A determinant of size four with two unit columns outside. -/
theorem det_withColumns_four (X : Matrix (Fin (2 + 2)) (Fin (2 + 2)) R) :
    (withColumns X (Pi.single 2 1) (Pi.single 3 1)).det = X 0 1 * X 1 2 - X 0 2 * X 1 1 := by
  simp [withColumns, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove, Pi.single_apply]
  ring

theorem lo_zero : Burau.lo (0 : Fin (2 + 1 - 1)) = (0 : Fin (2 + 1)) := rfl

theorem hi_one : Burau.hi (1 : Fin (2 + 1 - 1)) = (2 : Fin (2 + 1)) := rfl

/-- The letters on the first two strands exchange the first two colours. -/
theorem coloursBelow_zero (b : Bool) (u v w : Rˣ) :
    coloursBelow (n := 2) (0, b) ![u, v, w] = ![v, u, w] := by
  funext q; fin_cases q <;> rfl

/-- The letters on the last two strands exchange the last two colours. -/
theorem coloursBelow_one (b : Bool) (u v w : Rˣ) :
    coloursBelow (n := 2) (1, b) ![u, v, w] = ![u, w, v] := by
  funext q; fin_cases q <;> rfl

/-- The sum at the top of the Borromean word is `(u - u⁻¹) (v - v⁻¹) (w - w⁻¹)²`. -/
theorem topSum_borromeanWord {K : Type*} [Field K] (u v w : Kˣ) :
    topSum borromeanWord ![u, v, w] 2 = (((u : K) - (u⁻¹ : Kˣ)) * ((v : K) - (v⁻¹ : Kˣ)) *
      ((w : K) - (w⁻¹ : Kˣ))) * ((w : K) - (w⁻¹ : Kˣ)) := by
  rw [topSum_eq_det, show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    det_withColumns_four]
  simp only [borromeanWord, aboveProd, aboveUnit, coloursBelow_zero, coloursBelow_one, gapMatrix,
    lo_zero, hi_one,
    mul_gapLetter_zero, mul_gapLetter_one, Matrix.sub_apply, Matrix.one_apply, Matrix.cons_val,
    Fin.reduceEq, ↓reduceIte, cond_true, cond_false, Units.val_mul, Units.val_one]
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  have hw : (w : K) ≠ 0 := w.ne_zero
  simp only [Units.val_inv_eq_inv_val, mul_zero, mul_one, sub_zero,
    add_zero, zero_sub, neg_one_sq]
  field_simp
  ring

end Lescop
