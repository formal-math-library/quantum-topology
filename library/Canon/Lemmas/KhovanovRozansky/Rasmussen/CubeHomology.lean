/-
The cube of resolutions of a closed braid as a complex of Koszul factorizations: its homology,
and the wirings through which it is compared with the complex of the closure diagram.
-/
import Canon.KhovanovRozansky.Rasmussen
import Canon.Lemmas.Homology.Iterated
import Canon.Lemmas.KhovanovRozansky.Moves.RowPiece
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Gradings

/-!
# The `sl(n)` homology of a closed braid on Rasmussen's cube of resolutions

On the cube of resolutions of the closed braid of a word `w`, over the polynomial ring on the
marks, the sum `d₊ + d₋` is the differential of the Koszul factorization of every resolution
and `d_v` is the differential of the complex of Khovanov and Rozansky.  This file defines the
homology `H(H(C, d₊ + d₋), d_v*)` in the bidegrees of the `sl(n)` homology, and the two wirings
on the marks through which the complex of the closure diagram is compared with the cube.

## Main definitions

* `KhovanovRozansky.Rasmussen.krPiece`, `krHomology`: the pieces of the cube for the gradings of
  the `sl(n)` homology, and the homology `H(H(C, d₊ + d₋), d_v*)` of a bidegree.
* `KhovanovRozansky.Rasmussen.levelCodes`, `levelComplex`: the wiring of the closed braid with
  one variable for every mark, and its complex.
* `KhovanovRozansky.Rasmussen.rowPieces`, `rowComplex`: the normal form of the level wiring,
  in which every crossing is the tensor product of a complex of two Koszul factorizations of
  rank one with a Koszul factorization of rank one, and its complex.
* `KhovanovRozansky.Rasmussen.vertexRes`: the resolution at a vertex of the cube of the
  complexes of two terms.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-! ### The cube with `d₊ + d₋` and `d_v` -/

/-- The sum `d₊ + d₋` on the cube of resolutions over the polynomial ring on the marks, the
marks taking as values their variables, as a map of rational vector spaces: in every resolution
it is the differential of the Koszul factorization of the Koszul pairs. -/
noncomputable def dKoszulPoly : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
    CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  (dPlus n w MvPolynomial.X + dMinus n w MvPolynomial.X).restrictScalars ℚ

/-- The differential `d_v` on the cube of resolutions over the polynomial ring on the marks, the
marks taking as values their variables, as a map of rational vector spaces. -/
noncomputable def dVertPoly : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
    CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  (dVert w MvPolynomial.X).restrictScalars ℚ

/-- The elements of the cube of resolutions that have cube degree `i` and degree `j` for the
grading of the Koszul factorizations: the coefficient at a resolution `ε` and a set `I` with
`c` elements vanishes unless `cubeDegree w ε = i`, and is then a polynomial of degree
`j + m - n * writhe w + (n - 1) * c - qShift w ε I`, every variable having degree two.  For
these degrees `d₊ + d₋` raises `j` by `n + 1` and `d_v` raises `i` by one; at `c = m` they are
the degrees of `cubePiece`. -/
noncomputable def krPiece (i j : ℤ) : Submodule ℚ (CubeSpace w (MvPolynomial (Mark w) ℚ)) :=
  ⨅ ε : Fin w.length → Bool, ⨅ I : Finset (Mark w),
    Submodule.comap ((coeff w ε I).restrictScalars ℚ)
      (if cubeDegree w ε = i then
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ => (2 : ℤ))
          (j + m - n * writhe w + (n - 1) * (I.card : ℤ) - qShift w ε I)
      else ⊥)

/-- Membership in a piece of the cube for the gradings of the Koszul factorizations, by
coefficients. -/
theorem mem_krPiece_iff (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    z ∈ krPiece n w i j ↔ ∀ (ε : Fin w.length → Bool) (I : Finset (Mark w)),
      (cubeDegree w ε = i →
        HasDegree (z ε I) (j + m - n * writhe w + (n - 1) * (I.card : ℤ) - qShift w ε I)) ∧
      (cubeDegree w ε ≠ i → z ε I = 0) := by
  simp only [krPiece, Submodule.mem_iInf, Submodule.mem_comap]
  refine forall_congr' fun ε => forall_congr' fun I => ?_
  split_ifs with h
  · simp [h, MvPolynomial.mem_weightedHomogeneousSubmodule, HasDegree, coeff]
  · simp [h, coeff]

/-- The homology `H(H(C, d₊ + d₋), d_v*)` of the cube of resolutions in cube degree `i` and
degree `j`: the cycles of `d₊ + d₋` in the piece of bidegree `(i, j)` that `d_v` maps to
boundaries, modulo the boundaries in the piece and the images under `d_v` of the cycles in the
piece of bidegree `(i - 1, j)`.  Both parities of the Koszul factorizations are in it. -/
abbrev krHomology (i j : ℤ) : Type :=
  iterHomology (dKoszulPoly n w) (dVertPoly w) (krPiece n w (i - 1) j) (krPiece n w i j)

/-- The projection of the cube of resolutions onto the coefficients at the sets whose number of
elements has the parity `e`. -/
noncomputable def parityProj (e : ZMod 2) : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
    CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  LinearMap.pi fun ε => LinearMap.pi fun I =>
    if (I.card : ZMod 2) = e then (coeff w ε I).restrictScalars ℚ else 0

/-- The coefficients of the projection onto a parity. -/
theorem parityProj_apply (e : ZMod 2) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    parityProj w e z ε I = if (I.card : ZMod 2) = e then z ε I else 0 := by
  simp only [parityProj, LinearMap.pi_apply]
  split_ifs <;> rfl

/-! ### The level wiring -/

/-- The wiring of the closed braid of `w` on its marks: the crossing of every letter at its four
marks (in the order of Khovanov and Rozansky: below on the right, below on the left, above on
the left, above on the right; a generator is a negative crossing in their convention), an arc
from the mark above to the mark below at every other position of every letter, and the closing
arcs from the last level to level `0`. -/
def levelCodes : List (PieceCode (Mark w)) :=
  (List.ofFn fun j : Fin w.length =>
      PieceCode.crossing (!(w.get j).2)
        (below w j (rightPos (w.get j).1)) (below w j (leftPos (w.get j).1))
        (above w j (leftPos (w.get j).1)) (above w j (rightPos (w.get j).1))) ++
    ((List.finRange w.length).flatMap fun j =>
      ((List.finRange m).filter fun s =>
        s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map fun s =>
          PieceCode.arc (above w j s) (below w j s)) ++
    (List.finRange m).map fun s =>
      PieceCode.arc (toLex (Fin.last w.length, s)) (toLex (0, s))

/-- The boundary of a closed wiring: there is no boundary variable. -/
def noBoundary (ι : Type) : Fin 0 ⊕ Fin 0 → ι :=
  fun p => p.elim (fun i => i.elim0) fun i => i.elim0

/-- The boundary of a closed wiring is injective. -/
theorem noBoundary_injective (ι : Type) : Function.Injective (noBoundary ι) :=
  fun p => p.elim (fun i => i.elim0) fun i => i.elim0

/-- The complex of the level wiring of the closed braid of `w`, regarded over the rational
numbers. -/
noncomputable def levelComplex :
    CochainComplex (GradedFactorization (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false)) ℤ :=
  wiringComplex n (levelCodes w) (noBoundary (Mark w)) (boundaryPotential n fun _ => false)

/-! ### The normal form of the level wiring -/

/-- The complex of the two Koszul factorizations of rank one of the `j`-th letter, the first
tensor factor of the normal form of its crossing: `{α β, γ}` and `{α, β γ}` for `α = u₂`,
`β = x₁ - x₃`, `γ = x₄ - x₁`, where in the order of Khovanov and Rozansky the variables of the
crossing are `x₁`, `x₂` below on the right and on the left and `x₃`, `x₄` above on the left and
on the right. -/
noncomputable def rowPiece (j : Fin w.length) : complex.Piece (Mark w) n :=
  koszulRowPiece
    (hasDegree_wideEdgeU₂ n (below w j (rightPos (w.get j).1)) (below w j (leftPos (w.get j).1))
      (above w j (leftPos (w.get j).1)) (above w j (rightPos (w.get j).1)))
    ((HasDegree.X (below w j (rightPos (w.get j).1))).sub
      (HasDegree.X (above w j (leftPos (w.get j).1))))
    ((HasDegree.X (above w j (rightPos (w.get j).1))).sub
      (HasDegree.X (below w j (rightPos (w.get j).1))))
    (!(w.get j).2)

/-- The Koszul factorization of rank one of the Koszul pair at the mark `r` in the
resolution `ε`, with its potential. -/
noncomputable def rowFactor (ε : Fin w.length → Bool) (r : Mark w) :
    Σ p : MvPolynomial (Mark w) ℚ, GradedFactorization (Mark w) n p :=
  ⟨_, koszul n (rowPair n w MvPolynomial.X ε r).1 (rowPair n w MvPolynomial.X ε r).2
    (2 * n - wideShift w ε r) (hasDegree_rowPair_fst n w ε r)
    ((hasDegree_rowPair_snd n w ε r).congr (by ring))⟩

/-- The marks that are not the second mark of a letter, in increasing order. -/
noncomputable def plainMarks : List (Mark w) :=
  (Finset.univ.filter fun r : Mark w => ∀ j, r ≠ secondMark w j).sort (· ≤ ·)

/-- The tensor factors of the normal form of the level wiring: the complexes of two Koszul
factorizations of rank one of the letters, in the order of the word, followed by the Koszul
factorizations of rank one of the marks that are not second marks, in increasing order.  The
Koszul pair at such a mark is the same in every resolution. -/
noncomputable def rowPieces : List (complex.Piece (Mark w) n) :=
  List.ofFn (rowPiece n w) ++
    (plainMarks w).map fun r => complex.Piece.ofFactorization (rowFactor n w (fun _ => false) r).2

/-- The resolution at a vertex of the cube of the complexes of two terms of the letters: the
second term is the resolution with a wide edge at the inverse of a generator, and the oriented
resolution at a generator. -/
def vertexRes (t : Fin w.length → Bool) : Fin w.length → Bool :=
  fun j => t j == !(w.get j).2

open ZeroObject in
open Classical in
/-- The complex of the normal form of the level wiring, regarded over the rational numbers: the
tensor product of `rowPieces n w`, whose potential is zero.  It is the zero complex if the
potential were not zero. -/
noncomputable def rowComplex :
    CochainComplex (GradedFactorization (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false)) ℤ :=
  if h : (complex.Piece.tensorList (rowPieces n w)).1 =
      MvPolynomial.rename (noBoundary (Mark w)) (boundaryPotential n fun _ => false) then
    ((ofEqFunctor h ⋙ restrictFunctor (noBoundary (Mark w)) (noBoundary_injective (Mark w)) n
        (boundaryPotential n fun _ => false)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex.Piece.tensorList (rowPieces n w)).2
  else 0

end Rasmussen

end KhovanovRozansky
