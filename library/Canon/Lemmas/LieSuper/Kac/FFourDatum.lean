/-
Chevalley generators of the Lie superalgebra F(4).
-/
import Canon.Lemmas.LieSuper.Kac.ComplexTable
import Canon.Lemmas.LieSuper.Ladder.FFourData

/-!
# Chevalley generators of the Lie superalgebra `F(4)`

The model `LieSuperalgebraB.fFour` of `F(4)` is `sl(2) ⊕ so(7) ⊕ (k² ⊗ k⁸)`, with the homogeneous
basis `LieSuperalgebraB.PlaneTable.planeBasis`: the vectors `e`, `f`, `h` of `sl(2)` at the
places `0`, `1`, `2`, the basis `soSevenBasis` of `so(7)` at the places `3, …, 23`, and two
copies of the standard basis of the spinors `k⁸` at the places `24, …, 31` and `32, …, 39`.
The Lie algebra `so(7)` is given by antisymmetric matrices, so its commuting elements act
diagonally only over a field with a square root `I` of `-1`.  Over such a field of
characteristic zero this file lists elements `e i`, `f i`, `h i`, `i < 4`, with Gaussian integer
coefficients in this basis, and checks with the list programs of
`Canon.Lemmas.LieSuper.Kac.ComplexTable` that they are Chevalley generators of `fFour` whose
matrix is the matrix `LieSuperalgebraB.gramF` with its rows multiplied by `8`, `4`, `8`, `8`,
with the node `0` odd.

## Main results

* `LieSuperalgebraB.fFour_exists_cartanDatum`: Chevalley generators of `fFour` with the Gram
  matrix `gramF`, over a field of characteristic zero with a square root of `-1`.
* `LieSuperalgebraB.fFour_exists_cartanDatum_of_isAlgClosed`: the same over an algebraically
  closed field of characteristic zero.
-/

namespace LieSuperalgebraB

namespace FFourDatum

open LadderTable PlaneTable ComplexTable FFourData

attribute [local instance] decEqGauss

/-- The raising generators `e 0, …, e 3` of `fFour`: the real and the imaginary parts of their
coefficients in the basis.  The generator `e 0` is odd. -/
def raise : ℕ → Gauss
  | 0 => ([(26, 1), (30, 1)], [(25, -1), (29, -1)])
  | 1 => ([(13, 1)], [(8, 1)])
  | 2 => ([(4, 1), (10, 1)], [(5, -1), (9, 1)])
  | 3 => ([(15, 1), (19, 1)], [(16, -1), (18, 1)])
  | _ => ([], [])

/-- The lowering generators `f 0, …, f 3` of `fFour`: the real and the imaginary parts of their
coefficients in the basis. -/
def lower : ℕ → Gauss
  | 0 => ([(34, -1), (38, -1)], [(33, -1), (37, -1)])
  | 1 => ([(13, -1)], [(8, 1)])
  | 2 => ([(4, -1), (10, -1)], [(5, -1), (9, 1)])
  | 3 => ([(15, -1), (19, -1)], [(16, -1), (18, 1)])
  | _ => ([], [])

/-- The elements `h i = [e i, f i]` of `fFour`: combinations of `h` and of the vectors of `so(7)`
at the places `3`, `14` and `21`. -/
def cartan : ℕ → Gauss
  | 0 => ([(2, -12)], [(3, -4), (14, -4), (21, -4)])
  | 1 => ([], [(3, 4)])
  | 2 => ([], [(3, -8), (14, 8)])
  | 3 => ([], [(14, -8), (21, 8)])
  | _ => ([], [])

/-- The matrix of the generators: `[h i, e j] = matrixZ i j • e j`.  It is the matrix `gramF`
with its rows multiplied by `8`, `4`, `8`, `8`. -/
def matrixZ (i j : ℕ) : ℤ :=
  (([[0, -8, 0, 0], [-4, 8, -8, 0], [0, -16, 32, -16], [0, 0, -16, 32]] :
    List (List ℤ)).getD i []).getD j 0

/-- Forty iterated brackets of the generators that span `fFour`: the word `([k₁, …, k_m], k₀)`
stands for `[g k₁, [g k₂, … [g k_m, g k₀]]]`, where `g 0, …, g 7` are
`e 0, e 1, e 2, e 3, f 0, f 1, f 2, f 3`. -/
def words : List (List ℕ × ℕ) := [
  ([], 0), ([], 1), ([], 2), ([], 3), ([], 4), ([], 5), ([], 6), ([], 7), ([1], 0), ([4], 0),
  ([2], 1), ([5], 1), ([3], 2), ([6], 2), ([7], 3), ([5], 4), ([6], 5), ([7], 6), ([2, 1], 0),
  ([1, 2], 1), ([3, 2], 1), ([6, 5], 4), ([5, 6], 5), ([7, 6], 5), ([1, 2, 1], 0), ([3, 2, 1], 0),
  ([3, 1, 2], 1), ([5, 6, 5], 4), ([7, 6, 5], 4), ([7, 5, 6], 5), ([3, 1, 2, 1], 0),
  ([2, 3, 1, 2], 1), ([7, 5, 6, 5], 4), ([6, 7, 5, 6], 5), ([2, 3, 1, 2, 1], 0),
  ([6, 7, 5, 6, 5], 4), ([1, 2, 3, 1, 2, 1], 0), ([5, 6, 7, 5, 6, 5], 4),
  ([0, 1, 2, 3, 1, 2, 1], 0), ([4, 5, 6, 7, 5, 6, 5], 4)]

/-- The coefficients of the iterated brackets `words`. -/
def vectors : List Gauss := [
  ([(26, 1), (30, 1)], [(25, -1), (29, -1)]),
  ([(13, 1)], [(8, 1)]),
  ([(4, 1), (10, 1)], [(5, -1), (9, 1)]),
  ([(15, 1), (19, 1)], [(16, -1), (18, 1)]),
  ([(34, -1), (38, -1)], [(33, -1), (37, -1)]),
  ([(13, -1)], [(8, 1)]),
  ([(4, -1), (10, -1)], [(5, -1), (9, 1)]),
  ([(15, -1), (19, -1)], [(16, -1), (18, 1)]),
  ([(27, 2), (31, -2)], [(24, 2), (28, 2)]),
  ([(2, -12)], [(3, -4), (14, -4), (21, -4)]),
  ([(20, -4)], [(17, -4)]),
  ([], [(3, -4)]),
  ([(6, -4), (12, -4)], [(7, 4), (11, -4)]),
  ([], [(3, 8), (14, -8)]),
  ([], [(14, 8), (21, -8)]),
  ([(35, 2), (39, -2)], [(32, -2), (36, -2)]),
  ([(20, -4)], [(17, 4)]),
  ([(6, -4), (12, -4)], [(7, -4), (11, 4)]),
  ([(25, 8), (29, -8)], [(26, 8), (30, -8)]),
  ([(4, -8), (10, 8)], [(5, 8), (9, 8)]),
  ([(23, 16)], [(22, 16)]),
  ([(33, -8), (37, 8)], [(34, 8), (38, -8)]),
  ([(4, 8), (10, -8)], [(5, 8), (9, 8)]),
  ([(23, -16)], [(22, 16)]),
  ([(24, 16), (28, -16)], [(27, -16), (31, -16)]),
  ([(27, -32), (31, -32)], [(24, 32), (28, -32)]),
  ([(6, 32), (12, -32)], [(7, -32), (11, -32)]),
  ([(32, 16), (36, -16)], [(35, 16), (39, 16)]),
  ([(35, -32), (39, -32)], [(32, -32), (36, 32)]),
  ([(6, 32), (12, -32)], [(7, 32), (11, 32)]),
  ([(26, -64), (30, 64)], [(25, -64), (29, 64)]),
  ([(15, -128), (19, 128)], [(16, 128), (18, 128)]),
  ([(34, 64), (38, -64)], [(33, -64), (37, 64)]),
  ([(15, 128), (19, -128)], [(16, 128), (18, 128)]),
  ([(24, 256), (28, 256)], [(27, 256), (31, -256)]),
  ([(32, 256), (36, 256)], [(35, -256), (39, 256)]),
  ([(25, 512), (29, 512)], [(26, -512), (30, -512)]),
  ([(33, -512), (37, -512)], [(34, -512), (38, -512)]),
  ([], [(0, 12288)]),
  ([], [(1, 12288)])]

/-- For each of the forty basis vectors, a combination of the iterated brackets `vectors` that is
a non-zero integer multiple of it: the term `(t, a, b)` stands for `a + b I` times the `t`-th
iterated bracket. -/
def certList : List (List (ℕ × ℤ × ℤ)) := [
  [(38, 0, -1)],
  [(39, 0, -1)],
  [(9, -2, 0), (11, 6, 0), (13, 2, 0), (14, 1, 0)],
  [(11, 0, 1)],
  [(2, 8, 0), (6, -8, 0), (19, -1, 0), (22, 1, 0)],
  [(2, 0, 8), (6, 0, 8), (19, 0, -1), (22, 0, -1)],
  [(12, -8, 0), (17, -8, 0), (26, 1, 0), (29, 1, 0)],
  [(12, 0, -8), (17, 0, 8), (26, 0, 1), (29, 0, -1)],
  [(1, 0, -1), (5, 0, -1)],
  [(2, 0, -8), (6, 0, -8), (19, 0, -1), (22, 0, -1)],
  [(2, 8, 0), (6, -8, 0), (19, 1, 0), (22, -1, 0)],
  [(12, 0, 8), (17, 0, -8), (26, 0, 1), (29, 0, -1)],
  [(12, -8, 0), (17, -8, 0), (26, -1, 0), (29, -1, 0)],
  [(1, 1, 0), (5, -1, 0)],
  [(11, 0, 2), (13, 0, 1)],
  [(3, 128, 0), (7, -128, 0), (31, -1, 0), (33, 1, 0)],
  [(3, 0, 128), (7, 0, 128), (31, 0, -1), (33, 0, -1)],
  [(10, 0, 1), (16, 0, -1)],
  [(3, 0, -128), (7, 0, -128), (31, 0, -1), (33, 0, -1)],
  [(3, 128, 0), (7, -128, 0), (31, 1, 0), (33, -1, 0)],
  [(10, -1, 0), (16, -1, 0)],
  [(11, 0, 2), (13, 0, 1), (14, 0, 1)],
  [(20, 0, -1), (23, 0, -1)],
  [(20, 1, 0), (23, -1, 0)],
  [(8, 0, -128), (24, 16, 0), (25, 0, -8), (34, 1, 0)],
  [(0, 0, 512), (18, 64, 0), (30, 0, 8), (36, 1, 0)],
  [(0, 512, 0), (18, 0, -64), (30, -8, 0), (36, 0, 1)],
  [(8, 128, 0), (24, 0, 16), (25, -8, 0), (34, 0, -1)],
  [(8, 0, -128), (24, -16, 0), (25, 0, 8), (34, 1, 0)],
  [(0, 0, 512), (18, -64, 0), (30, 0, -8), (36, 1, 0)],
  [(0, 512, 0), (18, 0, 64), (30, 8, 0), (36, 0, 1)],
  [(8, -128, 0), (24, 0, 16), (25, -8, 0), (34, 0, 1)],
  [(15, 0, 128), (27, 16, 0), (28, 0, 8), (35, 1, 0)],
  [(4, 0, 512), (21, -64, 0), (32, 0, 8), (37, -1, 0)],
  [(4, -512, 0), (21, 0, -64), (32, 8, 0), (37, 0, 1)],
  [(15, 128, 0), (27, 0, -16), (28, -8, 0), (35, 0, 1)],
  [(15, 0, 128), (27, -16, 0), (28, 0, -8), (35, 1, 0)],
  [(4, 0, 512), (21, 64, 0), (32, 0, -8), (37, -1, 0)],
  [(4, -512, 0), (21, 0, 64), (32, -8, 0), (37, 0, 1)],
  [(15, -128, 0), (27, 0, -16), (28, -8, 0), (35, 0, -1)]]

/-- The integers `m` such that the combinations `certList` are `m` times the basis vectors. -/
def multList : List ℤ := [
  12288, 12288, 24, 4, 32, 32, 128, 128, 2, 32, 32, 128, 128, 2, 8, 512, 512, 8, 512, 512, 8, 8,
  32, 32, 1024, 2048, 2048, 1024, 1024, 2048, 2048, 1024, 1024, 2048, 2048, 1024, 1024, 2048, 2048,
  1024]

/-- The combination of the iterated brackets `vectors` that gives a multiple of the `j`-th basis
vector. -/
def certs (j : ℕ) : List (ℕ × ℤ × ℤ) :=
  certList.getD j []

/-- The integer `m` such that the combination `certs j` is `m` times the `j`-th basis vector. -/
def mult (j : ℕ) : ℤ :=
  multList.getD j 0

/-- The table of the brackets of the basis of `fFour`, cut down to the basis. -/
def table : ℕ → ℕ → List (ℕ × ℤ) :=
  bounded (3 + 21 + (8 + 8)) (planeTable 21 8 bracketList actList pairList (-3))

/-- The raising and the lowering generators are homogeneous: those at the node `0` are odd and
the others even. -/
theorem homog_raise_lower : ∀ i < 4,
    homog (fun m => decide (3 + 21 ≤ m)) (decide (i = 0)) (raise i) = true ∧
      homog (fun m => decide (3 + 21 ≤ m)) (decide (i = 0)) (lower i) = true := by
  decide +kernel

/-- Each raising generator has a non-zero coefficient. -/
theorem raise_ne_zero : ∀ i < 4, ∃ j < 3 + 21 + (8 + 8),
    coeff (raise i).1 j ≠ 0 ∨ coeff (raise i).2 j ≠ 0 := by
  decide +kernel

/-- The list program: `[e i, f i] = h i` and `[e i, f j] = 0` for `i ≠ j`. -/
theorem gbr_raise_lower : ∀ i < 4, ∀ j < 4,
    gbr table (raise i) (lower j) = if i = j then gnorm (cartan i) else ([], []) := by
  decide +kernel

/-- The list program: `[h i, h j] = 0`. -/
theorem gbr_cartan_cartan : ∀ i < 4, ∀ j < 4, gbr table (cartan i) (cartan j) = ([], []) := by
  decide +kernel

/-- The list program: `[h i, e j] = A i j e j`. -/
theorem gbr_cartan_raise : ∀ i < 4, ∀ j < 4,
    gbr table (cartan i) (raise j) = gsmul (matrixZ i j) 0 (raise j) := by
  decide +kernel

/-- The list program: `[h i, f j] = -A i j f j`. -/
theorem gbr_cartan_lower : ∀ i < 4, ∀ j < 4,
    gbr table (cartan i) (lower j) = gsmul (-matrixZ i j) 0 (lower j) := by
  decide +kernel

/-- The list program: the iterated brackets `words` of the generators are the vectors of the
list `vectors`. -/
theorem map_nest_words : words.map (nest table (gens 4 raise lower)) = vectors := by
  decide +kernel

/-- The list program: the combination `certs j` of the iterated brackets is `mult j` times the
`j`-th basis vector, and `mult j` is not zero. -/
theorem certVal_certs : ∀ j < 3 + 21 + (8 + 8),
    certVal vectors (certs j) = ([(j, mult j)], []) ∧ mult j ≠ 0 := by
  decide +kernel

end FFourDatum

section Main

open LadderTable PlaneTable ComplexTable FFourData FFourDatum

variable (K : Type*) [Field K] [CharZero K]

/-- **Chevalley generators of `F(4)`.** Over a field of characteristic zero with a square root
`I` of `-1`, the Lie superalgebra `fFour` has Chevalley generators `e i`, `f i`, `h i`,
`i < 4`, whose matrix is the Gram matrix `gramF` of the simple roots of `F(4)` with its rows
multiplied by `8`, `4`, `8`, `8`, the node `0` being odd. -/
theorem fFour_exists_cartanDatum (I : K) (hI : I * I = -1) :
    ∃ d : (fFour K).CartanDatum (Fin 4), d.HasGram (gramF K) (parityAt 4 0) := by
  have hM : (Matrix.of fun i j : Fin 4 => ((matrixZ i j : ℤ) : K)) =
      !![0, -8, 0, 0; -4, 8, -8, 0; 0, -16, 32, -16; 0, 0, -16, 32] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixZ]
  have hdet : (Matrix.of fun i j : Fin 4 => ((matrixZ i j : ℤ) : K)).det ≠ 0 := by
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
    norm_num
  obtain ⟨d, hA, hp⟩ := exists_cartanDatum
    (planeBasis (ρ := spinAct K) (B := dotProductBilin K K) (Φ := spinPair K) (c := -3)
      (soSevenBasis K) (Pi.basisFun K (Fin 8)) spinAct_lie (fun s t => dotProduct_comm s t)
      dotProduct_spinAct spinPair_antisymm lie_spinPair spinAct_spinPair_add)
    (fun m => decide (3 + 21 ≤ m)) (fun _ => rfl)
    (planeTable 21 8 bracketList actList pairList (-3))
    (bracket_planeBasis (ρ := spinAct K) (B := dotProductBilin K K) (Φ := spinPair K) (c := -3)
      (soSevenBasis K) (Pi.basisFun K (Fin 8)) spinAct_lie (fun s t => dotProduct_comm s t)
      dotProduct_spinAct spinPair_antisymm lie_spinPair spinAct_spinPair_add bracketList actList
      pairList (-3) (by norm_num) (lie_soSevenBasis K) (spinAct_soSevenBasis K)
      (spinPair_basisFun K) (dotProductBilin_basisFun K))
    hI 4 raise lower cartan matrixZ (fun i => decide (i = 0)) words vectors certs mult
    homog_raise_lower raise_ne_zero gbr_raise_lower gbr_cartan_cartan gbr_cartan_raise
    gbr_cartan_lower map_nest_words certVal_certs hdet
  refine ⟨d, ?_, ![8, 4, 8, 8], fun i => ?_, fun i j => ?_⟩
  · rw [hp]
    funext i
    fin_cases i <;> simp [parityAt]
  · fin_cases i <;> simp
  · rw [hA]
    fin_cases i <;> fin_cases j <;> simp [matrixZ, gramF] <;> norm_num

/-- **Chevalley generators of `F(4)`** over an algebraically closed field of characteristic
zero: the Lie superalgebra `fFour` has Chevalley generators whose matrix is the Gram matrix
`gramF` with its rows multiplied by `8`, `4`, `8`, `8`, the node `0` being odd. -/
theorem fFour_exists_cartanDatum_of_isAlgClosed [IsAlgClosed K] :
    ∃ d : (fFour K).CartanDatum (Fin 4), d.HasGram (gramF K) (parityAt 4 0) := by
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  exact fFour_exists_cartanDatum K I (by rw [← hI, pow_two])

end Main

end LieSuperalgebraB
