import Canon.Lemmas.KhovanovRozansky.Moves.BigonPoly
import Canon.Lemmas.KhovanovRozansky.Moves.RowPiece
import Canon.Lemmas.KhovanovRozansky.Moves.StrandForm

/-!
# The normal form of the wiring of two strands of opposite directions that cross twice

The wiring of the second Reidemeister move for two strands of opposite directions, with a
negative crossing below a positive one, has the four ends `x₀, …, x₃` and two inner variables.
After the exclusion of one inner variable and a shift of the other, its complex is a tensor
product, over the polynomial ring in `x₀, …, x₃` and one more variable `y`, of three factors
made of the polynomials of `KhovanovRozansky.Bigon`:

* `P`: the complex `{-f0, (y - d) A} → {-f0 (y - d), A}` of two Koszul factorizations of rank
  one, with the map `(1, y - d)`, in cohomological degrees `-1` and `0`;
* `Q`: the complex `{-f2 y, -A} → {-f2, -y A}`, with the map `(y, 1)`, in cohomological degrees
  `0` and `1`;
* the Koszul factorization `{p, e}` in cohomological degree `0`.

This file defines the three factors and their tensor product and computes its potential.

* `KhovanovRozansky.bigonRowP`, `KhovanovRozansky.bigonRowQ`, `KhovanovRozansky.bigonRowK`: the
  three factors.
* `KhovanovRozansky.bigonNormalPiece`: their tensor product.
* `KhovanovRozansky.bigonNormalPiece_fst`: its potential is that of the two strands.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

open complex Bigon

/-- The first factor of the normal form: the complex `{-f0, (y - d) A} → {-f0 (y - d), A}` of
two Koszul factorizations of rank one, with the map `(1, y - d)`, in cohomological degrees `-1`
and `0`.  It is the complex of `α = -f0`, `β = y - d`, `γ = A` for a negative crossing. -/
noncomputable def bigonRowP (n : ℕ) : Piece (Fin 5) n :=
  koszulRowPiece (hasDegree_f0 n).neg ((HasDegree.X 4).sub hasDegree_d) hasDegree_A false

/-- The second factor of the normal form: the complex `{-f2 y, -A} → {-f2, -y A}` of two Koszul
factorizations of rank one, with the map `(y, 1)`, in cohomological degrees `0` and `1`.  It is
the complex of `α = -f2`, `β = y`, `γ = -A` for a positive crossing. -/
noncomputable def bigonRowQ (n : ℕ) : Piece (Fin 5) n :=
  koszulRowPiece (hasDegree_f2 n).neg (HasDegree.X 4) hasDegree_A.neg true

/-- The third factor of the normal form: the Koszul factorization `{p, e}`. -/
noncomputable def bigonRowK (n : ℕ) : GradedFactorization (Fin 5) n (p n * e) :=
  koszul n (p n) e (2 * n) (hasDegree_p n) (hasDegree_e.congr (by ring))

/-- The normal form of the wiring of two strands of opposite directions that cross twice, a
negative crossing below a positive one: the tensor product of the two complexes of Koszul
factorizations of rank one and of the Koszul factorization `{p, e}`, over the polynomial ring
in the four ends and the variable `y`. -/
noncomputable def bigonNormalPiece (n : ℕ) : Piece (Fin 5) n :=
  (bigonRowP n).tensor ((bigonRowQ n).tensor (Piece.ofFactorization (bigonRowK n)))

/-- The potential of two strands, in the first four of five variables. -/
theorem rename_castSucc_strandPotential (n : ℕ) :
    rename (Fin.castSucc : Fin 4 → Fin 5) (strandPotential n 2) = Bigon.w n := by
  unfold strandPotential Bigon.w
  rw [Fin.sum_univ_two]
  simp only [map_add, map_sub, map_pow, rename_X]
  have h0 : (Fin.castSucc (Fin.castAdd 2 (0 : Fin 2)) : Fin 5) = 0 := rfl
  have h1 : (Fin.castSucc (Fin.castAdd 2 (1 : Fin 2)) : Fin 5) = 1 := rfl
  have h2 : (Fin.castSucc (Fin.natAdd 2 (0 : Fin 2)) : Fin 5) = 2 := rfl
  have h3 : (Fin.castSucc (Fin.natAdd 2 (1 : Fin 2)) : Fin 5) = 3 := rfl
  rw [h0, h1, h2, h3]
  ring

/-- The potential of the normal form is the potential of the two strands. -/
theorem bigonNormalPiece_fst (n : ℕ) :
    (bigonNormalPiece n).1 = rename (Fin.castSucc : Fin 4 → Fin 5) (strandPotential n 2) := by
  rw [rename_castSucc_strandPotential, ← Bigon.potential_eq, ← Bigon.sub_mul_f0, ← Bigon.mul_f2]
  show -f0 n * ((X 4 - d) * A) + (-f2 n * (X 4 * -A) + p n * e) = _
  ring

end KhovanovRozansky
