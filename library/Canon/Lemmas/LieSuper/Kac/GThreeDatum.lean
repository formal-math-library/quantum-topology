/-
Chevalley generators of the Lie superalgebra G(3).
-/
import Canon.Lemmas.LieSuper.Kac.ComplexTable
import Canon.Lemmas.LieSuper.Ladder.GThreeData

/-!
# Chevalley generators of the Lie superalgebra `G(3)`

The model `LieSuperalgebraB.gThree` of `G(3)` is `sl(2) ⊕ G₂ ⊕ (k² ⊗ k⁷)`, with the homogeneous
basis `LieSuperalgebraB.PlaneTable.planeBasis`: the vectors `e`, `f`, `h` of `sl(2)` at the
places `0`, `1`, `2`, the basis `gTwoBas` of `G₂` at the places `3, …, 16`, and two copies of the
standard basis of `k⁷` at the places `17, …, 23` and `24, …, 30`.  The Lie algebra `G₂` is given
by antisymmetric matrices, so its commuting elements act diagonally only over a field with a
square root `I` of `-1`.  Over such a field of characteristic zero this file lists elements
`e i`, `f i`, `h i`, `i < 3`, with Gaussian integer coefficients in this basis, and checks with
the list programs of `Canon.Lemmas.LieSuper.Kac.ComplexTable` that they are Chevalley
generators of `gThree` whose matrix is four times the Gram matrix `LieSuperalgebraB.gramG`,
with the node `0` odd.

## Main results

* `LieSuperalgebraB.gThree_exists_cartanDatum`: Chevalley generators of `gThree` with the Gram
  matrix `gramG`, over a field of characteristic zero with a square root of `-1`.
* `LieSuperalgebraB.gThree_exists_cartanDatum_of_isAlgClosed`: the same over an algebraically
  closed field of characteristic zero.
-/

namespace LieSuperalgebraB

namespace GThreeDatum

open LadderTable PlaneTable ComplexTable GThreeTable

attribute [local instance] decEqGauss

/-- The raising generators `e 0`, `e 1`, `e 2` of `gThree`: the real and the imaginary parts of
their coefficients in the basis.  The generator `e 0` is odd. -/
def raise : ℕ → Gauss
  | 0 => ([(19, 1)], [(18, -1)])
  | 1 => ([(11, 2), (12, 1)], [(9, 2), (10, -1)])
  | 2 => ([(8, 1)], [(6, 1)])
  | _ => ([], [])

/-- The lowering generators `f 0`, `f 1`, `f 2` of `gThree`: the real and the imaginary parts of
their coefficients in the basis. -/
def lower : ℕ → Gauss
  | 0 => ([(26, 1)], [(25, 1)])
  | 1 => ([(11, 2), (12, 1)], [(9, -2), (10, 1)])
  | 2 => ([(8, 3)], [(6, -3)])
  | _ => ([], [])

/-- The elements `h i = [e i, f i]` of `gThree`: combinations of `h` and of the vectors of `G₂` at
the places `3` and `4`. -/
def cartan : ℕ → Gauss
  | 0 => ([(2, 8)], [(3, 8), (4, -4)])
  | 1 => ([], [(3, -4), (4, 8)])
  | 2 => ([], [(4, -12)])
  | _ => ([], [])

/-- The matrix of the generators: `[h i, e j] = matrixZ i j • e j`.  It is four times the Gram
matrix `gramG`. -/
def matrixZ (i j : ℕ) : ℤ :=
  (([[0, 4, 0], [4, -8, 12], [0, 12, -24]] : List (List ℤ)).getD i []).getD j 0

/-- Thirty-one iterated brackets of the generators that span `gThree`: the word
`([k₁, …, k_m], k₀)` stands for `[g k₁, [g k₂, … [g k_m, g k₀]]]`, where `g 0, …, g 5` are
`e 0, e 1, e 2, f 0, f 1, f 2`. -/
def words : List (List ℕ × ℕ) := [
  ([], 0), ([], 1), ([], 2), ([], 3), ([], 4), ([], 5), ([1], 0), ([3], 0), ([2], 1), ([4], 1),
  ([5], 2), ([4], 3), ([5], 4), ([2, 1], 0), ([1, 2], 1), ([5, 4], 3), ([4, 5], 4), ([1, 2, 1], 0),
  ([1, 1, 2], 1), ([4, 5, 4], 3), ([4, 4, 5], 4), ([1, 1, 2, 1], 0), ([2, 1, 1, 2], 1),
  ([4, 4, 5, 4], 3), ([5, 4, 4, 5], 4), ([2, 1, 1, 2, 1], 0), ([5, 4, 4, 5, 4], 3),
  ([1, 2, 1, 1, 2, 1], 0), ([4, 5, 4, 4, 5, 4], 3), ([0, 1, 2, 1, 1, 2, 1], 0),
  ([3, 4, 5, 4, 4, 5, 4], 3)]

/-- The coefficients of the iterated brackets `words`. -/
def vectors : List Gauss := [
  ([(19, 1)], [(18, -1)]),
  ([(11, 2), (12, 1)], [(9, 2), (10, -1)]),
  ([(8, 1)], [(6, 1)]),
  ([(26, 1)], [(25, 1)]),
  ([(11, 2), (12, 1)], [(9, -2), (10, 1)]),
  ([(8, 3)], [(6, -3)]),
  ([(22, 2)], [(23, 2)]),
  ([(2, 8)], [(3, 8), (4, -4)]),
  ([(13, -4), (14, 2)], [(15, -4), (16, -2)]),
  ([], [(3, 4), (4, -8)]),
  ([], [(4, 12)]),
  ([(29, 2)], [(30, -2)]),
  ([(13, -12), (14, 6)], [(15, 12), (16, 6)]),
  ([(21, 4)], [(20, 4)]),
  ([(7, -16), (8, 8)], [(5, 16), (6, 8)]),
  ([(28, 12)], [(27, -12)]),
  ([(7, -48), (8, 24)], [(5, -48), (6, -24)]),
  ([], [(17, 16)]),
  ([(14, -48)], [(16, -48)]),
  ([], [(24, -48)]),
  ([(14, -144)], [(16, 144)]),
  ([(21, 32)], [(20, -32)]),
  ([(12, 96)], [(10, 96)]),
  ([(28, 96)], [(27, 96)]),
  ([(12, 864)], [(10, -864)]),
  ([(22, -64)], [(23, 64)]),
  ([(29, -576)], [(30, -576)]),
  ([(19, 128)], [(18, 128)]),
  ([(26, 1152)], [(25, -1152)]),
  ([(0, -2048)], []),
  ([(1, 18432)], [])]

/-- For each of the thirty-one basis vectors, a combination of the iterated brackets `vectors`
that is a non-zero integer multiple of it: the term `(t, a, b)` stands for `a + b I` times the
`t`-th iterated bracket. -/
def certList : List (List (ℕ × ℤ × ℤ)) := [
  [(29, -1, 0)],
  [(30, 1, 0)],
  [(7, 1, 0), (9, -2, 0), (10, -1, 0)],
  [(9, 0, -3), (10, 0, -2)],
  [(10, 0, -1)],
  [(2, 0, 24), (5, 0, -8), (14, 0, -3), (16, 0, 1)],
  [(2, 0, -3), (5, 0, 1)],
  [(2, 24, 0), (5, 8, 0), (14, -3, 0), (16, -1, 0)],
  [(2, 3, 0), (5, 1, 0)],
  [(1, 0, -864), (4, 0, 864), (22, 0, -9), (24, 0, 1)],
  [(22, 0, -9), (24, 0, 1)],
  [(1, 864, 0), (4, 864, 0), (22, -9, 0), (24, -1, 0)],
  [(22, 9, 0), (24, 1, 0)],
  [(8, -72, 0), (12, -24, 0), (18, -3, 0), (20, -1, 0)],
  [(18, -3, 0), (20, -1, 0)],
  [(8, 0, 72), (12, 0, -24), (18, 0, -3), (20, 0, 1)],
  [(18, 0, 3), (20, 0, -1)],
  [(17, 0, -1)],
  [(0, 0, 128), (27, 0, -1)],
  [(0, 128, 0), (27, 1, 0)],
  [(13, 0, -8), (21, 0, 1)],
  [(13, 8, 0), (21, 1, 0)],
  [(6, 32, 0), (25, -1, 0)],
  [(6, 0, -32), (25, 0, -1)],
  [(19, 0, 1)],
  [(3, 0, -1152), (28, 0, 1)],
  [(3, 1152, 0), (28, 1, 0)],
  [(15, 0, 8), (23, 0, -1)],
  [(15, 8, 0), (23, 1, 0)],
  [(11, 288, 0), (26, -1, 0)],
  [(11, 0, 288), (26, 0, 1)]]

/-- The integers `m` such that the combinations `certList` are `m` times the basis vectors. -/
def multList : List ℤ := [
  2048, 18432, 8, 12, 12, 96, 6, 96, 6, 3456, 1728, 3456, 1728, 576, 288, 576, 288, 16, 256, 256,
  64, 64, 128, 128, 48, 2304, 2304, 192, 192, 1152, 1152]

/-- The combination of the iterated brackets `vectors` that gives a multiple of the `j`-th basis
vector. -/
def certs (j : ℕ) : List (ℕ × ℤ × ℤ) :=
  certList.getD j []

/-- The integer `m` such that the combination `certs j` is `m` times the `j`-th basis vector. -/
def mult (j : ℕ) : ℤ :=
  multList.getD j 0

/-- The table of the brackets of the basis of `gThree`, cut down to the basis. -/
def table : ℕ → ℕ → List (ℕ × ℤ) :=
  bounded (3 + 14 + (7 + 7)) (planeTable 14 7 gTwoLieTable gTwoActTable gTwoPairTable (-4))

/-- The raising and the lowering generators are homogeneous: those at the node `0` are odd and
the others even. -/
theorem homog_raise_lower : ∀ i < 3,
    homog (fun m => decide (3 + 14 ≤ m)) (decide (i = 0)) (raise i) = true ∧
      homog (fun m => decide (3 + 14 ≤ m)) (decide (i = 0)) (lower i) = true := by
  decide +kernel

/-- Each raising generator has a non-zero coefficient. -/
theorem raise_ne_zero : ∀ i < 3, ∃ j < 3 + 14 + (7 + 7),
    coeff (raise i).1 j ≠ 0 ∨ coeff (raise i).2 j ≠ 0 := by
  decide +kernel

/-- The list program: `[e i, f i] = h i` and `[e i, f j] = 0` for `i ≠ j`. -/
theorem gbr_raise_lower : ∀ i < 3, ∀ j < 3,
    gbr table (raise i) (lower j) = if i = j then gnorm (cartan i) else ([], []) := by
  decide +kernel

/-- The list program: `[h i, h j] = 0`. -/
theorem gbr_cartan_cartan : ∀ i < 3, ∀ j < 3, gbr table (cartan i) (cartan j) = ([], []) := by
  decide +kernel

/-- The list program: `[h i, e j] = A i j e j`. -/
theorem gbr_cartan_raise : ∀ i < 3, ∀ j < 3,
    gbr table (cartan i) (raise j) = gsmul (matrixZ i j) 0 (raise j) := by
  decide +kernel

/-- The list program: `[h i, f j] = -A i j f j`. -/
theorem gbr_cartan_lower : ∀ i < 3, ∀ j < 3,
    gbr table (cartan i) (lower j) = gsmul (-matrixZ i j) 0 (lower j) := by
  decide +kernel

/-- The list program: the iterated brackets `words` of the generators are the vectors of the
list `vectors`. -/
theorem map_nest_words : words.map (nest table (gens 3 raise lower)) = vectors := by
  decide +kernel

/-- The list program: the combination `certs j` of the iterated brackets is `mult j` times the
`j`-th basis vector, and `mult j` is not zero. -/
theorem certVal_certs : ∀ j < 3 + 14 + (7 + 7),
    certVal vectors (certs j) = ([(j, mult j)], []) ∧ mult j ≠ 0 := by
  decide +kernel

end GThreeDatum

section Main

open LadderTable PlaneTable ComplexTable GThreeTable GThreeDatum

variable (K : Type*) [Field K] [CharZero K]

/-- **Chevalley generators of `G(3)`.** Over a field of characteristic zero with a square root
`I` of `-1`, the Lie superalgebra `gThree` has Chevalley generators `e i`, `f i`, `h i`,
`i < 3`, whose matrix is four times the Gram matrix `gramG` of the simple roots of `G(3)`, the
node `0` being odd. -/
theorem gThree_exists_cartanDatum (I : K) (hI : I * I = -1) :
    ∃ d : (gThree K).CartanDatum (Fin 3), d.HasGram (gramG K) (parityAt 3 0) := by
  have hdet : (Matrix.of fun i j : Fin 3 => ((matrixZ i j : ℤ) : K)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp [matrixZ]
  obtain ⟨d, hA, hp⟩ := exists_cartanDatum
    (planeBasis (gTwoBas K) (Pi.basisFun K (Fin 7)) gTwoAct_lie (fun s t => dotProduct_comm s t)
      dotProduct_gTwoAct gTwoPair_antisymm lie_gTwoPair gTwoAct_gTwoPair_add)
    (fun m => decide (3 + 14 ≤ m)) (fun _ => rfl)
    (planeTable 14 7 gTwoLieTable gTwoActTable gTwoPairTable (-4))
    (bracket_planeBasis (gTwoBas K) (Pi.basisFun K (Fin 7)) gTwoAct_lie
      (fun s t => dotProduct_comm s t) dotProduct_gTwoAct gTwoPair_antisymm lie_gTwoPair
      gTwoAct_gTwoPair_add gTwoLieTable gTwoActTable gTwoPairTable (-4) (by norm_num)
      (gTwoBas_lie K) (gTwoAct_gTwoBas K) (gTwoPair_basisFun K) (dotProduct_basisFun K))
    hI 3 raise lower cartan matrixZ (fun i => decide (i = 0)) words vectors certs mult
    homog_raise_lower raise_ne_zero gbr_raise_lower gbr_cartan_cartan gbr_cartan_raise
    gbr_cartan_lower map_nest_words certVal_certs hdet
  refine ⟨d, ?_, fun _ => 4, fun _ => by norm_num, fun i j => ?_⟩
  · rw [hp]
    funext i
    fin_cases i <;> simp [parityAt]
  · rw [hA]
    fin_cases i <;> fin_cases j <;> simp [matrixZ, gramG] <;> norm_num

/-- **Chevalley generators of `G(3)`** over an algebraically closed field of characteristic
zero: the Lie superalgebra `gThree` has Chevalley generators whose matrix is four times the
Gram matrix `gramG`, the node `0` being odd. -/
theorem gThree_exists_cartanDatum_of_isAlgClosed [IsAlgClosed K] :
    ∃ d : (gThree K).CartanDatum (Fin 3), d.HasGram (gramG K) (parityAt 3 0) := by
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  exact gThree_exists_cartanDatum K I (by rw [← hI, pow_two])

end Main

end LieSuperalgebraB
