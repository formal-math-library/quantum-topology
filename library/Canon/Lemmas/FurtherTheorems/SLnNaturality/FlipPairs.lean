/-
The values of the arcs of a square before and after a diagonal exchange.
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerMatrix
import Canon.Lemmas.QuantumTrace.SLn.FaceTorus

/-!
# The arc matrices of a square

Two triangles `f₁` and `f₂` that share the side `k₁` of the first and `k₂` of the second form a
square with the sides `0, 1, 2, 3`, counted counterclockwise from the side `k₁ + 1` of `f₁`.  In
the torus of the faces an arc of the square from the side `i` to the side `j` has as values the
entries of a matrix `squareMatrix i j`: an arc matrix of one triangle, or the product of two when
the arc crosses the diagonal.

A diagonal exchange rotates the numbering of the sides by one step, so an arc with the matrix
`squareMatrix i j` in the new triangulation has in the old one the matrix
`squareMatrix (i + 1) (j + 1)`.  The set `flipPairs` collects these pairs of values.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {n : ℕ}

/-- The matrix of the arcs of a triangle from the side `x` to another side `y`: the row is the state
at the tail and the column the state at the head. -/
def arcMatrix (z : (SmallVertex n → ℤ) → B) (x y : Fin 3) : Matrix (Fin n) (Fin n) B :=
  if y = x + 1 then bottomMatrix n (cornerFamily z (x + 2)) else topMatrix n (cornerFamily z x)

/-- The matrix of the arcs of a square from the side `i` to another side `j`.  The first triangle
has the sides `0` and `1`, the second the sides `2` and `3`; the diagonal is the side `k₁` of the
first and the side `k₂` of the second. -/
def squareMatrix (z₁ z₂ : (SmallVertex n → ℤ) → B) (k₁ k₂ : Fin 3) (i j : Fin 4) :
    Matrix (Fin n) (Fin n) B :=
  let side : Fin 4 → Fin 3 := ![k₁ + 1, k₁ + 2, k₂ + 1, k₂ + 2]
  if i < 2 then
    if j < 2 then arcMatrix z₁ (side i) (side j)
    else arcMatrix z₁ (side i) k₁ * arcMatrix z₂ k₂ (side j)
  else
    if j < 2 then arcMatrix z₂ (side i) k₂ * arcMatrix z₁ k₁ (side j)
    else arcMatrix z₂ (side i) (side j)

variable {F : Type*} [Fintype F]

/-- The monomials of one face in the torus of the faces. -/
def faceFamily (n : ℕ) (w : Rˣ) (f : F) (k : SmallVertex n → ℤ) :
    QuantumTorus R w (faceForm n F) :=
  QuantumTorus.e w (faceForm n F) (singleFace f k)

/-- The pairs of values in the torus of the faces, in the new and in the old triangulation, of the
arcs of the square of a diagonal exchange and of the monomials of the other faces. -/
def flipPairs (n : ℕ) (w : Rˣ) (f₁ f₂ : F) (k₁ k₂ : Fin 3) :
    Set (QuantumTorus R w (faceForm n F) × QuantumTorus R w (faceForm n F)) :=
  {p | ∃ (f : F) (k : SmallVertex n → ℤ), f ≠ f₁ ∧ f ≠ f₂ ∧
      p = (faceFamily n w f k, faceFamily n w f k)} ∪
    {p | ∃ (i j : Fin 4) (s t : Fin n), i ≠ j ∧
      p = (squareMatrix (faceFamily n w f₁) (faceFamily n w f₂) k₁ k₂ i j s t,
        squareMatrix (faceFamily n w f₁) (faceFamily n w f₂) k₁ k₂ (i + 1) (j + 1) s t)}

end FurtherTheorems.SLnNaturality
