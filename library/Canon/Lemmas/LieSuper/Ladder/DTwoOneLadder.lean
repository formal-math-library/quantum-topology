import Canon.Lemmas.LieSuper.Ladder.Functional
import Canon.Lemmas.LieSuper.Ladder.TableCoord
import Canon.Lemmas.LieSuper.Ladder.DTwoOneCoord
import Canon.Lemmas.LieSuper.DTwoOneForm

/-!
# The ladder operators of `D(2,1;2)`

On the Lie superalgebra `D(2,1;2)`, in the model `LieSuperalgebraB.dTwoOne 3 (-1) (-2)` with
the form `LieSuperalgebraB.dTwoOneForm 3 (-1) (-2)`, the ladder operators with three and with
five rungs multiply the bracket `[h, e]` of the first copy of `sl(2)` by `1 / 3` and by
`7 / 27`. These are the values `-9 s ^ 3` and `-63 s ^ 5` at `s = -1 / 3`.

The brackets of the seventeen basis vectors and the dual vectors are integer combinations of
the basis up to the denominator `12`; they come from the formulas of the bracket and of the form
in coordinates, and the list program of `Canon.Lemmas.LieSuper.Ladder.Table` is run on them by the
kernel.

## Main results

* `LieSuperalgebraB.dTwoOneTwo_ladderCoord_three`,
  `LieSuperalgebraB.dTwoOneTwo_ladderCoord_five`: the two ladder operators on `[h, e]`.
* `LieSuperalgebraB.exists_isDTwoOneAlpha_two_hasLadderValue`: a simple metrized Lie
  superalgebra isomorphic to `D(2,1;2)` with ladder values `-9 s ^ 3` and `-63 s ^ 5` for some
  `s ≠ 0`.
-/

universe u

namespace LieSuperalgebraB

open LadderTable

/-! ### The tables -/

/-- The coordinates of the brackets of `D(2,1;2)`, with parameters `3`, `-1`, `-2`: the `m`-th
list has the triples `(a, b, c)` such that the `m`-th coordinate of `[x, y]` is the sum of the
`c * x_a * y_b`. -/
def dTwoOneTwoCobracket : List (List (Fin 17 × Fin 17 × ℤ)) :=
  [[(0, 2, -2), (2, 0, 2), (9, 12, 6), (10, 11, -6), (11, 10, -6), (12, 9, 6)],
    [(1, 2, 2), (2, 1, -2), (13, 16, -6), (14, 15, 6), (15, 14, 6), (16, 13, -6)],
    [(0, 1, 1), (1, 0, -1), (9, 16, -3), (10, 15, 3), (11, 14, 3), (12, 13, -3), (13, 12, -3),
      (14, 11, 3), (15, 10, 3), (16, 9, -3)],
    [(3, 5, -2), (5, 3, 2), (9, 14, -2), (10, 13, 2), (13, 10, 2), (14, 9, -2)],
    [(4, 5, 2), (5, 4, -2), (11, 16, 2), (12, 15, -2), (15, 12, -2), (16, 11, 2)],
    [(3, 4, 1), (4, 3, -1), (9, 16, 1), (10, 15, -1), (11, 14, 1), (12, 13, -1), (13, 12, -1),
      (14, 11, 1), (15, 10, -1), (16, 9, 1)],
    [(6, 8, -2), (8, 6, 2), (9, 15, -4), (11, 13, 4), (13, 11, 4), (15, 9, -4)],
    [(7, 8, 2), (8, 7, -2), (10, 16, 4), (12, 14, -4), (14, 12, -4), (16, 10, 4)],
    [(6, 7, 1), (7, 6, -1), (9, 16, 2), (10, 15, 2), (11, 14, -2), (12, 13, -2), (13, 12, -2),
      (14, 11, -2), (15, 10, 2), (16, 9, 2)],
    [(0, 13, 1), (2, 9, 1), (3, 11, 1), (5, 9, 1), (6, 10, 1), (8, 9, 1), (9, 2, -1),
      (9, 5, -1), (9, 8, -1), (10, 6, -1), (11, 3, -1), (13, 0, -1)],
    [(0, 14, 1), (2, 10, 1), (3, 12, 1), (5, 10, 1), (7, 9, 1), (8, 10, -1), (9, 7, -1),
      (10, 2, -1), (10, 5, -1), (10, 8, 1), (12, 3, -1), (14, 0, -1)],
    [(0, 15, 1), (2, 11, 1), (4, 9, 1), (5, 11, -1), (6, 12, 1), (8, 11, 1), (9, 4, -1),
      (11, 2, -1), (11, 5, 1), (11, 8, -1), (12, 6, -1), (15, 0, -1)],
    [(0, 16, 1), (2, 12, 1), (4, 10, 1), (5, 12, -1), (7, 11, 1), (8, 12, -1), (10, 4, -1),
      (11, 7, -1), (12, 2, -1), (12, 5, 1), (12, 8, 1), (16, 0, -1)],
    [(1, 9, 1), (2, 13, -1), (3, 15, 1), (5, 13, 1), (6, 14, 1), (8, 13, 1), (9, 1, -1),
      (13, 2, 1), (13, 5, -1), (13, 8, -1), (14, 6, -1), (15, 3, -1)],
    [(1, 10, 1), (2, 14, -1), (3, 16, 1), (5, 14, 1), (7, 13, 1), (8, 14, -1), (10, 1, -1),
      (13, 7, -1), (14, 2, 1), (14, 5, -1), (14, 8, 1), (16, 3, -1)],
    [(1, 11, 1), (2, 15, -1), (4, 13, 1), (5, 15, -1), (6, 16, 1), (8, 15, 1), (11, 1, -1),
      (13, 4, -1), (15, 2, 1), (15, 5, 1), (15, 8, -1), (16, 6, -1)],
    [(1, 12, 1), (2, 16, -1), (4, 14, 1), (5, 16, -1), (7, 15, 1), (8, 16, -1), (12, 1, -1),
      (14, 4, -1), (15, 7, -1), (16, 2, 1), (16, 5, 1), (16, 8, 1)]]

/-- The matrix of the form `dTwoOneForm 3 (-1) (-2)` in the basis of `D(2,1;2)`, as the list of
its non-zero entries. -/
def dTwoOneTwoGram : List (Fin 17 × Fin 17 × ℤ) :=
  [(0, 1, 2), (1, 0, 2), (2, 2, 4), (3, 4, -6), (4, 3, -6), (5, 5, -12), (6, 7, -3), (7, 6, -3),
    (8, 8, -6), (9, 16, -12), (10, 15, 12), (11, 14, 12), (12, 13, -12), (13, 12, 12),
    (14, 11, -12), (15, 10, -12), (16, 9, 12)]

/-- Twelve times the dual vectors of the basis of `D(2,1;2)`, as combinations of the basis. -/
def dTwoOneTwoDual : List (List (ℕ × ℤ)) :=
  [[(1, 6)], [(0, 6)], [(2, 3)], [(4, -2)], [(3, -2)], [(5, -1)], [(7, -4)], [(6, -4)],
    [(8, -2)], [(16, -1)], [(15, 1)], [(14, 1)], [(13, -1)], [(12, 1)], [(11, -1)], [(10, -1)],
    [(9, 1)]]

/-- The table of the brackets of the basis vectors of `D(2,1;2)`. -/
noncomputable def dTwoOneTwoTB : ℕ → ℕ → List (ℕ × ℤ) :=
  coordTable (n := 17) fun m => dTwoOneTwoCobracket.getD m []

/-- The lists `dTwoOneTwoDual` as a function of the place. -/
def dTwoOneTwoDL (c : ℕ) : List (ℕ × ℤ) :=
  dTwoOneTwoDual.getD c []

/-- The odd places of the basis of `D(2,1;α)`: the last eight. -/
def dTwoOneOdd (c : ℕ) : Bool :=
  decide (9 ≤ c)

/-- The lists of the dual vectors invert the matrix of the form up to the factor `12`. -/
theorem dTwoOneTwoDL_gram (j c : Fin 17) :
    ((dTwoOneTwoDL c).map fun f => f.2 * coeffPair dTwoOneTwoGram j f.1).sum =
      if j = c then 12 else 0 := by
  revert j c
  decide +kernel

/-- The list program for the ladder operator with three rungs of `D(2,1;2)`. -/
theorem dTwoOneTwo_ladderCoord_three :
    ladderCoord 17 dTwoOneTwoTB dTwoOneTwoDL dTwoOneOdd 3 2 0 0 = 1152 := by
  decide +kernel

/-- The list program for the ladder operator with five rungs of `D(2,1;2)`. -/
theorem dTwoOneTwo_ladderCoord_five :
    ladderCoord 17 dTwoOneTwoTB dTwoOneTwoDL dTwoOneOdd 5 2 0 0 = 129024 := by
  decide +kernel

/-! ### The model -/

section Model

variable {K : Type u} [Field K]

/-- The coordinates of a bracket of `D(2,1;2)` as the bilinear expressions of the table. -/
theorem dTwoOneTwo_repr_bracket (hσ : (3 : K) + -1 + -2 = 0) (x y : dTwoOneSubmodule K)
    (m : Fin 17) :
    (dTwoOneBasis 3 (-1) (-2) hσ).basis.repr ((dTwoOne 3 (-1) (-2) hσ).bracket x y) m =
      bilin (dTwoOneTwoCobracket.getD m []) ((dTwoOneBasis 3 (-1) (-2) hσ).basis.repr x)
        ((dTwoOneBasis 3 (-1) (-2) hσ).basis.repr y) := by
  have hx : ⇑((dTwoOneBasis 3 (-1) (-2) hσ).basis.repr x) = dTwoOneCoord K x :=
    funext (dTwoOneBasis_repr _ _ _ hσ x)
  have hy : ⇑((dTwoOneBasis 3 (-1) (-2) hσ).basis.repr y) = dTwoOneCoord K y :=
    funext (dTwoOneBasis_repr _ _ _ hσ y)
  rw [dTwoOneBasis_repr, dTwoOneCoord_bracket, hx, hy]
  generalize dTwoOneCoord K x = u
  generalize dTwoOneCoord K y = v
  fin_cases m <;> simp [dTwoOneBracketCoord, bilin, dTwoOneTwoCobracket] <;> ring

/-- The form of `D(2,1;2)` as the bilinear expression of the table. -/
theorem dTwoOneTwo_form (hσ : (3 : K) + -1 + -2 = 0) (x y : dTwoOneSubmodule K) :
    dTwoOneForm (3 : K) (-1) (-2) x y =
      bilin dTwoOneTwoGram ((dTwoOneBasis 3 (-1) (-2) hσ).basis.repr x)
        ((dTwoOneBasis 3 (-1) (-2) hσ).basis.repr y) := by
  have hx : ⇑((dTwoOneBasis 3 (-1) (-2) hσ).basis.repr x) = dTwoOneCoord K x :=
    funext (dTwoOneBasis_repr _ _ _ hσ x)
  have hy : ⇑((dTwoOneBasis 3 (-1) (-2) hσ).basis.repr y) = dTwoOneCoord K y :=
    funext (dTwoOneBasis_repr _ _ _ hσ y)
  rw [dTwoOneForm_eq_coord, hx, hy]
  generalize dTwoOneCoord K x = u
  generalize dTwoOneCoord K y = v
  simp [dTwoOneFormCoord, bilin, dTwoOneTwoGram]
  ring

/-- The brackets of the basis vectors of `D(2,1;2)` are the combinations of the table. -/
theorem dTwoOneTwo_bracket_basis (hσ : (3 : K) + -1 + -2 = 0) (a j : Fin 17) :
    (dTwoOne 3 (-1) (-2) hσ).bracket ((dTwoOneBasis 3 (-1) (-2) hσ).basis a)
        ((dTwoOneBasis 3 (-1) (-2) hσ).basis j) =
      comb (extend (dTwoOneBasis 3 (-1) (-2) hσ).basis) (dTwoOneTwoTB a j) :=
  bracket_basis_eq_comb (dTwoOneBasis 3 (-1) (-2) hσ) (fun m => dTwoOneTwoCobracket.getD m [])
    (dTwoOneTwo_repr_bracket hσ) a j

/-- The bracket `[h, e]` of the first copy of `sl(2)` in `D(2,1;2)` is `2 e`. -/
theorem dTwoOneTwo_bracket_two_zero (hσ : (3 : K) + -1 + -2 = 0) :
    (dTwoOne 3 (-1) (-2) hσ).bracket ((dTwoOneBasis 3 (-1) (-2) hσ).basis 2)
        ((dTwoOneBasis 3 (-1) (-2) hσ).basis 0) =
      (2 : K) • (dTwoOneBasis 3 (-1) (-2) hσ).basis 0 := by
  have h1 := dTwoOneTwo_bracket_basis hσ 2 0
  have h2 : dTwoOneTwoTB ((2 : Fin 17) : ℕ) ((0 : Fin 17) : ℕ) = [(0, 2)] := rfl
  have h3 : extend (dTwoOneBasis 3 (-1) (-2) hσ).basis 0 =
      (dTwoOneBasis 3 (-1) (-2) hσ).basis 0 := extend_val _ 0
  rw [h1, h2, comb_cons, comb_nil, add_zero, h3, ← Int.cast_smul_eq_zsmul K]
  norm_num

end Model

/-! ### The ladder operators -/

section Ladder

variable {K : Type u} [Field K] [CharZero K]

/-- The model of `D(2,1;2)` with its form is metrized. -/
theorem dTwoOneTwo_isMetrized (hσ : (3 : K) + -1 + -2 = 0) :
    (dTwoOne 3 (-1) (-2) hσ).IsMetrized (dTwoOneForm (3 : K) (-1) (-2)) :=
  dTwoOne_isMetrized two_ne_zero 3 (-1) (-2) hσ (by norm_num) (by norm_num) (by norm_num)

/-- The dual vectors of the basis of `D(2,1;2)` are a twelfth of the combinations of the
lists. -/
theorem dTwoOneTwo_dualVec (hσ : (3 : K) + -1 + -2 = 0) (c : Fin 17) :
    dualVec (dTwoOneForm (3 : K) (-1) (-2)) (dTwoOneBasis 3 (-1) (-2) hσ).basis c =
      ((12 : ℤ) : K)⁻¹ • comb (extend (dTwoOneBasis 3 (-1) (-2) hσ).basis) (dTwoOneTwoDL c) :=
  dualVec_eq_smul_comb (dTwoOneTwo_isMetrized hσ) (dTwoOneBasis 3 (-1) (-2) hσ) dTwoOneTwoGram
    dTwoOneTwoDL 12 (dTwoOneTwo_form hσ) dTwoOneTwoDL_gram (by norm_num) c

/-- The model of `D(2,1;2)` is simple. -/
theorem dTwoOneTwo_isSimple (hσ : (3 : K) + -1 + -2 = 0) : (dTwoOne 3 (-1) (-2) hσ).IsSimple :=
  dTwoOne_isSimple two_ne_zero 3 (-1) (-2) hσ (by norm_num) (by norm_num) (by norm_num)

/-- The model of `D(2,1;2)` with its form has the ladder value `c` with `k` rungs, when the list
program gives the corresponding coordinate at `e` for the ladder operator of `ad h` at `e`, for the
first copy of `sl(2)`. -/
theorem dTwoOneTwo_hasLadderValue [IsAlgClosed K] (hσ : (3 : K) + -1 + -2 = 0) {k : ℕ} {c : K}
    (hc : (-1 : K) ^ (k + 1) * ((12 : ℤ) : K)⁻¹ ^ k *
      (ladderCoord 17 dTwoOneTwoTB dTwoOneTwoDL dTwoOneOdd k 2 0 0 : K) = c * 2) :
    (dTwoOne 3 (-1) (-2) hσ).HasLadderValue (dTwoOneForm (3 : K) (-1) (-2)) k c := by
  have hdeg (c : Fin 17) : (dTwoOneBasis (3 : K) (-1) (-2) hσ).degree c =
      if dTwoOneOdd c then 1 else 0 := by
    rw [dTwoOneBasis_degree, dTwoOneOdd]
    by_cases hc : (c : ℕ) < 9
    · rw [if_pos hc, if_neg]
      simpa using hc
    · rw [if_neg hc, if_pos]
      simpa using hc
  have h := coord_ladderOp (dTwoOneTwo_isMetrized hσ) (dTwoOneBasis 3 (-1) (-2) hσ) dTwoOneOdd hdeg
    dTwoOneTwoTB (dTwoOneTwo_bracket_basis hσ) dTwoOneTwoDL _ (dTwoOneTwo_dualVec hσ) k 2 0 0 rfl
  have h2 : (dTwoOneBasis (3 : K) (-1) (-2) hσ).basis.coord 0 ((dTwoOne 3 (-1) (-2) hσ).bracket
      ((dTwoOneBasis 3 (-1) (-2) hσ).basis 2) ((dTwoOneBasis 3 (-1) (-2) hσ).basis 0)) = 2 := by
    rw [dTwoOneTwo_bracket_two_zero, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  refine (dTwoOneTwo_isMetrized hσ).hasLadderValue_of_apply (dTwoOneTwo_isSimple hσ)
    (dTwoOneBasis 3 (-1) (-2) hσ) ?_ _ (h2.trans_ne two_ne_zero) (h.trans (hc.trans (by rw [h2])))
  have h1 := (dTwoOneBasis (3 : K) (-1) (-2) hσ).mem_part 2
  rwa [dTwoOneBasis_degree, if_pos (by decide)] at h1

/-- **The ladder values of `D(2,1;2)`.** There is a simple Lie superalgebra isomorphic to
`D(2,1;2)` over every algebraically closed field of characteristic zero, metrized by a form for
which the ladder operators with three and with five rungs have the values `-9 s ^ 3` and
`-63 s ^ 5`, for a scalar `s ≠ 0`. -/
theorem exists_isDTwoOneAlpha_two_hasLadderValue [IsAlgClosed K] :
    ∃ (L₀ : Type u) (_ : AddCommGroup L₀) (_ : Module K L₀) (_ : FiniteDimensional K L₀)
      (g₀ : LieSuperalgebraB K L₀) (B₀ : LinearMap.BilinForm K L₀) (s : K),
      g₀.IsSimple ∧ g₀.IsDTwoOneAlpha 2 ∧ g₀.IsMetrized B₀ ∧ s ≠ 0 ∧
        g₀.HasLadderValue B₀ 3 (-9 * s ^ 3) ∧ g₀.HasLadderValue B₀ 5 (-63 * s ^ 5) := by
  have hσ : (3 : K) + -1 + -2 = 0 := by norm_num
  have h12 : (1 + 2 : K) = 3 := by norm_num
  refine ⟨dTwoOneSubmodule K, inferInstance, inferInstance,
    Module.Finite.of_basis (dTwoOneBasis 3 (-1) (-2) hσ).basis, dTwoOne 3 (-1) (-2) hσ,
    dTwoOneForm 3 (-1) (-2), -1 / 3, dTwoOneTwo_isSimple hσ, ?_, dTwoOneTwo_isMetrized hσ,
    by norm_num, dTwoOneTwo_hasLadderValue hσ ?_, dTwoOneTwo_hasLadderValue hσ ?_⟩
  · rw [IsDTwoOneAlpha, h12]
    exact dTwoOne_isSubquotientOf 3 (-1) (-2) hσ
  · rw [dTwoOneTwo_ladderCoord_three]
    norm_num
  · rw [dTwoOneTwo_ladderCoord_five]
    norm_num

end Ladder

end LieSuperalgebraB
