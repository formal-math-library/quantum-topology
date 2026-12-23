/-
The Burau representation modulo a number at `t = -1`.
-/
import Canon.Lemmas.BraidRep.WeilTrace

/-!
# The Burau matrices at `t = -1`

The letters of a braid word act on `(ℤ/p)ⁿ` by `BraidRep.burauLetter`.  This is the official Burau
representation `Burau.burau` with the variable `t` replaced by `-1` and the integers reduced modulo
`p`: the matrix of the braid of a word acts as the letters of the word do one after the other, the
last one first.  A word with one letter is the case of a generator or of its inverse.

## Main statements

* `Published2.Links.Braid.burau_mulVec_eq_foldr_burauLetter`: the action of a braid word.
* `Published2.Links.Braid.burau_mulVec_eq_burauLetter`: the action of a letter.
-/

namespace Published2.Links.Braid

open Burau
open BraidRep (burauLetter mulVec_eq_burauLetter)

variable {n p : ℕ}

/-- The value at `t = -1` of the official Burau matrix of a braid, modulo `p`. -/
theorem map_burau_eq_rep (β : _root_.Braid.BraidGroup n) :
    (burau n β : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map
        (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod p)) (-1)) =
      rep (-1 : (ZMod p)ˣ) 1 n β := by
  have h : Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom (ZMod p)) (-1) :
      LaurentPolynomial ℤ →+* ZMod p) : LaurentPolynomial ℤ →* ZMod p) tUnit = -1 :=
    Units.ext ((LaurentPolynomial.eval₂_T _ _ 1).trans (congrArg Units.val (zpow_one (-1))))
  rw [burau_eq_rep, ← rep_map, h, map_one]

/-- **The official Burau representation at `t = -1` modulo `p`** sends the braid of a word to the
composite of the maps of the letters of the word. -/
theorem burau_mulVec_eq_foldr_burauLetter (w : List (Fin (n - 1) × Bool)) (y : Fin n → ZMod p) :
    ((burau n (_root_.Braid.BraidGroup.mk n (FreeGroup.mk w)) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map
          (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod p)) (-1))).mulVec y =
      w.foldr burauLetter y := by
  rw [map_burau_eq_rep, rep_mk]
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Units.val_mul, ← Matrix.mulVec_mulVec, ih,
      mulVec_eq_burauLetter, List.foldr_cons]

/-- The official Burau representation at `t = -1` modulo `p` sends a generator of the braid group,
or its inverse, to the map of this letter. -/
theorem burau_mulVec_eq_burauLetter (i : Fin (n - 1)) (b : Bool) (y : Fin n → ZMod p) :
    ((burau n (cond b (_root_.Braid.BraidGroup.σ i) (_root_.Braid.BraidGroup.σ i)⁻¹) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map
          (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod p)) (-1))).mulVec y =
      burauLetter (i, b) y := by
  rw [map_burau_eq_rep, ← mulVec_eq_burauLetter]
  cases b <;> simp [rep_σ]

end Published2.Links.Braid
