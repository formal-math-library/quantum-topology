/-
The product of the corner minors of a matrix.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Triangular
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The product of the corner minors

Over a commutative ring the lower right corner blocks of a matrix are invertible if and only if the
product of their determinants is.
-/

namespace FurtherTheory.QuiverAzumaya

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The product of the lower right corner minors of a matrix. -/
def cornerMinors : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | _ + 1, A => A.det * cornerMinors (A.submatrix Fin.succ Fin.succ)

/-- The corner blocks are invertible if and only if the product of the corner minors is. -/
theorem isUnit_cornerMinors : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) R},
    IsUnit (cornerMinors A) ↔ HasCorners A
  | 0, _ => iff_of_true isUnit_one trivial
  | _ + 1, A => IsUnit.mul_iff.trans
      (and_congr (Matrix.isUnit_iff_isUnit_det A).symm isUnit_cornerMinors)

/-- Homomorphisms keep the product of the corner minors. -/
theorem map_cornerMinors (f : R →+* S) : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
    f (cornerMinors A) = cornerMinors (A.map f)
  | 0, _ => map_one f
  | _ + 1, A => (map_mul f _ _).trans (congrArg₂ (· * ·) (f.map_det A) (map_cornerMinors f _))

end FurtherTheory.QuiverAzumaya
