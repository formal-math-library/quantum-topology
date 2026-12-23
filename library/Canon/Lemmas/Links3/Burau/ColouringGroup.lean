/-
Lemmas on the colouring group of a closed braid.
-/
import Canon.Lemmas.Burau.Alexander
import Canon.Lemmas.Burau.Rep
import Canon.Published3.Burau.ColouringGroup

/-!
# The colouring group of a closed braid

The matrix `Published3.colouringMatrix β` is the two-parameter Burau matrix `Burau.rep (-1) 1 n β`,
over the integers and, after reduction, over every commutative ring. Its rows sum to `1`, so
constant colourings are fixed.

## Main statements

* `Published3.colouringMatrix_map`: the image of the matrix in a commutative ring.
* `Published3.colouringMatrix_mul`: the matrix of a product of braids.
* `Published3.colouringMatrix_sum`: the rows sum to `1`.
-/

namespace Published3

open Burau LaurentPolynomial

variable {n : ℕ}

/-- The Burau matrix at `t = -1` is the two-parameter Burau matrix at `x = -1` and `y = 1`. -/
theorem colouringMatrix_eq_rep (β : Braid.BraidGroup n) :
    colouringMatrix β = (rep (-1 : ℤˣ) 1 n β : Matrix (Fin n) (Fin n) ℤ) := by
  have h1 : Units.map (eval₂ (RingHom.id ℤ) (-1) : LaurentPolynomial ℤ →* ℤ) tUnit = -1 := by
    refine Units.ext ?_
    rw [Units.coe_map, tUnit_val]
    simp
  have h := rep_map (eval₂ (RingHom.id ℤ) (-1)) tUnit 1 β
  rw [h1, map_one] at h
  rw [colouringMatrix, burau_eq_rep, h]

/-- The image in a commutative ring of the Burau matrix at `t = -1`. -/
theorem colouringMatrix_map (R : Type*) [CommRing R] (β : Braid.BraidGroup n) :
    (colouringMatrix β).map (Int.castRingHom R) =
      (rep (-1 : Rˣ) 1 n β : Matrix (Fin n) (Fin n) R) := by
  have h1 : Units.map (Int.castRingHom R : ℤ →* R) (-1) = -1 := Units.ext (by simp)
  rw [colouringMatrix_eq_rep, ← rep_map (Int.castRingHom R) (-1) 1 β, h1, map_one]

/-- The matrix of a product of braids is the product of the matrices. -/
theorem colouringMatrix_mul (β γ : Braid.BraidGroup n) :
    colouringMatrix (β * γ) = colouringMatrix β * colouringMatrix γ := by
  simp only [colouringMatrix_eq_rep, map_mul, Units.val_mul]

/-- The rows of the Burau matrix at `t = -1` sum to `1`. -/
theorem colouringMatrix_sum (β : Braid.BraidGroup n) (k : Fin n) :
    ∑ l, colouringMatrix β k l = 1 := by
  have h := congrFun (rep_mulVec_fixedVec (-1 : ℤˣ) 1 β) k
  rw [← colouringMatrix_eq_rep] at h
  simpa [Matrix.mulVec, dotProduct, fixedVec] using h

end Published3
