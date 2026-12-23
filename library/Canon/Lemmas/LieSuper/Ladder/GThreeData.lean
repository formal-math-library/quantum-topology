import Canon.Lemmas.LieSuper.Ladder.PlaneTable

/-!
# The tables of the Lie superalgebra `G(3)`

The Lie superalgebra `LieSuperalgebraB.gThree` is `sl(2) ⊕ G₂ ⊕ (k² ⊗ k⁷)`.  This file lists
the three tables of integers that `Canon.Lemmas.LieSuper.Ladder.PlaneTable` asks for, in the
basis `gTwoBasis` of `G₂` and the standard basis of `k⁷`: the brackets in `G₂`, the action of
`G₂` on `k⁷` and the pairing of `k⁷` with values in `G₂`; and the dual vectors of the basis of
`G₂` for the trace form.  Each table is compared with the integer matrices of
`Canon.Lemmas.LieSuper.OctCross` by a decidable check.
-/

open Matrix

namespace LieSuperalgebraB

namespace GThreeTable

open LadderTable

/-- The brackets of the matrices `gTwoBasis`, as lists of coefficients of the same matrices. -/
def gTwoLieList : List (List (List (ℕ × ℤ))) := [
  [[], [], [(4, 1)], [(5, -1)], [(2, -1)], [(3, 1)], [(9, -1)], [(9, -2)], [(7, -1)], [(7, 2)],
    [(12, 1), (13, 1)], [(13, 1)], [(10, -1), (11, 1)], [(11, -1)]],
  [[], [], [(5, 1)], [(5, -2)], [(3, 1)], [(3, 2)], [(8, 1)], [(9, -1)], [(6, -1)], [(7, 1)],
    [(12, 1)], [(13, -1)], [(10, -1)], [(11, 1)]],
  [[(4, -1)], [(5, -1)], [], [], [(0, 1)], [(1, 1)], [(10, -2)], [(10, -1)], [(12, -1)],
    [(12, 1), (13, 1)], [(6, 2)], [(6, 1)], [(8, 1)], [(8, -1), (9, -1)]],
  [[(5, 1)], [(5, 2)], [], [], [(1, -1)], [(1, -2)], [(10, 1)], [(11, 1)], [(12, -1)],
    [(13, -1)], [(6, -1)], [(7, -1)], [(8, 1)], [(9, 1)]],
  [[(2, 1)], [(3, -1)], [(0, -1)], [(1, 1)], [], [], [(12, -1), (13, -1)], [(12, 1), (13, 1)],
    [(11, -1)], [(10, 1)], [(9, -1)], [(8, 1)], [(6, 1), (7, -1)], [(6, 1), (7, -1)]],
  [[(3, -1)], [(3, -2)], [(1, -1)], [(1, 2)], [], [], [(12, -1)], [(13, 1)], [(10, -1)],
    [(11, 1)], [(8, 1)], [(9, -1)], [(6, 1)], [(7, -1)]],
  [[(9, 1)], [(8, -1)], [(10, 2)], [(10, -1)], [(12, 1), (13, 1)], [(12, 1)], [], [], [(1, 1)],
    [(0, -1)], [(2, -2)], [(2, -1)], [(5, -1)], [(4, -1), (5, 1)]],
  [[(9, 2)], [(9, 1)], [(10, 1)], [(11, -1)], [(12, -1), (13, -1)], [(13, -1)], [], [], [(0, 1)],
    [(0, -2)], [(2, -1)], [(3, 1)], [(4, 1), (5, -1)], [(5, 1)]],
  [[(7, 1)], [(6, 1)], [(12, 1)], [(12, 1)], [(11, 1)], [(10, 1)], [(1, -1)], [(0, -1)], [], [],
    [(5, -1)], [(4, -1)], [(2, -2), (3, -2)], [(2, 1), (3, 1)]],
  [[(7, -2)], [(7, -1)], [(12, -1), (13, -1)], [(13, 1)], [(10, -1)], [(11, -1)], [(0, 1)],
    [(0, 2)], [], [], [(4, 1)], [(5, 1)], [(2, 1), (3, 1)], [(3, -1)]],
  [[(12, -1), (13, -1)], [(12, -1)], [(6, -2)], [(6, 1)], [(9, 1)], [(8, -1)], [(2, 2)],
    [(2, 1)], [(5, 1)], [(4, -1)], [], [], [(1, 1)], [(0, 1), (1, -1)]],
  [[(13, -1)], [(13, 1)], [(6, -1)], [(7, 1)], [(8, -1)], [(9, 1)], [(2, 1)], [(3, -1)],
    [(4, 1)], [(5, -1)], [], [], [(0, -1), (1, 1)], [(0, 2), (1, -2)]],
  [[(10, 1), (11, -1)], [(10, 1)], [(8, -1)], [(8, -1)], [(6, -1), (7, 1)], [(6, -1)], [(5, 1)],
    [(4, -1), (5, 1)], [(2, 2), (3, 2)], [(2, -1), (3, -1)], [(1, -1)], [(0, 1), (1, -1)], [], []],
  [[(11, 1)], [(11, -1)], [(8, 1), (9, 1)], [(9, -1)], [(6, -1), (7, 1)], [(7, 1)],
    [(4, 1), (5, -1)], [(5, -1)], [(2, -1), (3, -1)], [(3, 1)], [(0, -1), (1, 1)],
    [(0, -2), (1, 2)], [], []]]

/-- The images of the basis vectors of `k⁷` under the matrices `gTwoBasis`, as lists of
coefficients. -/
def gTwoActList : List (List (List (ℕ × ℤ))) := [
  [[], [(2, -1)], [(1, 1)], [], [], [(6, -1)], [(5, 1)]],
  [[], [], [], [(4, -1)], [(3, 1)], [(6, -1)], [(5, 1)]],
  [[(2, -1)], [], [(0, 1)], [], [(6, -1)], [], [(4, 1)]],
  [[], [], [], [(5, -1)], [(6, 1)], [(3, 1)], [(4, -1)]],
  [[(1, -1)], [(0, 1)], [], [], [(5, -1)], [(4, 1)], []],
  [[], [], [], [(6, -1)], [(5, -1)], [(4, 1)], [(3, 1)]],
  [[(4, -1)], [], [(6, 1)], [], [(0, 1)], [], [(2, -1)]],
  [[], [(5, -1)], [(6, 1)], [], [], [(1, 1)], [(2, -1)]],
  [[(3, -1)], [], [(5, 1)], [(0, 1)], [], [(2, -1)], []],
  [[], [(6, -1)], [(5, -1)], [], [], [(2, 1)], [(1, 1)]],
  [[(6, -1)], [], [(4, -1)], [], [(2, 1)], [], [(0, 1)]],
  [[], [(3, -1)], [(4, -1)], [(1, 1)], [(2, 1)], [], []],
  [[(5, -1)], [], [(3, -1)], [(2, 1)], [], [(0, 1)], []],
  [[], [(4, -1)], [(3, 1)], [(2, -1)], [(1, 1)], [], []]]

/-- The derivations `D(e_m, e_m')` of the octonions, as lists of coefficients of the matrices
`gTwoBasis`. -/
def gTwoPairList : List (List (List (ℕ × ℤ))) := [
  [[], [(4, -4), (5, 2)], [(2, -4), (3, -2)], [(8, -4), (9, -2)], [(6, -4), (7, 2)],
    [(12, -4), (13, -2)], [(10, -4), (11, 2)]],
  [[(4, 4), (5, -2)], [], [(0, -4), (1, 2)], [(10, 2), (11, -4)], [(12, -2), (13, -4)],
    [(6, 2), (7, -4)], [(8, -2), (9, -4)]],
  [[(2, 4), (3, 2)], [(0, 4), (1, -2)], [], [(12, -2), (13, 2)], [(10, -2), (11, -2)],
    [(8, 2), (9, -2)], [(6, 2), (7, 2)]],
  [[(8, 4), (9, 2)], [(10, -2), (11, 4)], [(12, 2), (13, -2)], [], [(0, 2), (1, -4)],
    [(2, -2), (3, -4)], [(4, 2), (5, -4)]],
  [[(6, 4), (7, -2)], [(12, 2), (13, 4)], [(10, 2), (11, 2)], [(0, -2), (1, 4)], [],
    [(4, -2), (5, -2)], [(2, -2), (3, 2)]],
  [[(12, 4), (13, 2)], [(6, -2), (7, 4)], [(8, -2), (9, 2)], [(2, 2), (3, 4)], [(4, 2), (5, 2)],
    [], [(0, -2), (1, -2)]],
  [[(10, 4), (11, -2)], [(8, 2), (9, 4)], [(6, -2), (7, -2)], [(4, -2), (5, 4)],
    [(2, 2), (3, -2)], [(0, 2), (1, 2)], []]]

/-- The table of the brackets of the basis of `G₂`. -/
def gTwoLieTable (k l : ℕ) : List (ℕ × ℤ) :=
  (gTwoLieList.getD k []).getD l []

/-- The table of the action of the basis of `G₂` on the basis of `k⁷`. -/
def gTwoActTable (k m : ℕ) : List (ℕ × ℤ) :=
  (gTwoActList.getD k []).getD m []

/-- The table of the pairing of the basis of `k⁷` with values in `G₂`. -/
def gTwoPairTable (m m' : ℕ) : List (ℕ × ℤ) :=
  (gTwoPairList.getD m []).getD m' []

/-- The lists of the dual vectors of the basis of `G₂` for `-2` times the trace form, times `24`:
the vector dual to the matrix with the coordinate `(a, b)` is `-D(e_a, e_b)`. -/
def gTwoDualTable (k : ℕ) : List (ℕ × ℤ) :=
  (gTwoPairTable (gTwoRow (Fin.ofNat 14 k)).1.1 (gTwoRow (Fin.ofNat 14 k)).1.2).map
    fun e => (e.1, -1 * e.2)

/-- The table `gTwoLieTable` lists the coordinates of the commutators, computed from the table of
the action. -/
theorem coeff_gTwoLieTable : ∀ k l j : Fin 14, coeff (gTwoLieTable k l) j =
    coeff (adList gTwoActTable k (gTwoActTable l (gTwoRow j).1.2)) (gTwoRow j).1.1 -
      coeff (adList gTwoActTable l (gTwoActTable k (gTwoRow j).1.2)) (gTwoRow j).1.1 := by
  decide +kernel

/-- The table `gTwoActTable` lists the columns of the integer matrices `gTwoBasisZ`. -/
theorem coeff_gTwoActTable : ∀ (k : Fin 14) (m a : Fin 7),
    coeff (gTwoActTable k m) a = gTwoBasisZ k a m := by
  decide +kernel

/-- The table `gTwoPairTable` lists the coordinates of the integer matrices `octD`. -/
theorem coeff_gTwoPairTable : ∀ (m m' : Fin 7) (j : Fin 14),
    coeff (gTwoPairTable m m') j = octD m m' (gTwoRow j).1.1 (gTwoRow j).1.2 := by
  simp only [octD, Fin.sum_univ_seven]
  decide +kernel

section Basis

attribute [local instance] LieRing.ofAssociativeRing

variable (F : Type*) [Field F] [CharZero F]

/-- The coordinates of the Lie algebra `G₂`. -/
def gTwoCoord : gTwo F ≃ₗ[F] (Fin 14 → F) where
  toFun X := fun k => (X : Matrix (Fin 7) (Fin 7) F) (gTwoRow k).1.1 (gTwoRow k).1.2
  invFun c := ⟨∑ k, c k • gTwoBasis F k,
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (gTwoBasis_mem F k)⟩
  left_inv X := Subtype.ext (eq_sum_gTwoBasis (coe_mem_gTwoSubmodule X)).symm
  right_inv c := by
    funext j
    simp [Matrix.sum_apply, gTwoBasis_apply, gTwoBasisZ_coord]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The basis `gTwoBasis` of the Lie algebra `G₂`. -/
noncomputable def gTwoBas : Module.Basis (Fin 14) F (gTwo F) :=
  Module.Basis.ofEquivFun (gTwoCoord F)

/-- The matrices of the basis of `G₂`. -/
theorem coe_gTwoBas (k : Fin 14) :
    ((gTwoBas F k : gTwo F) : Matrix (Fin 7) (Fin 7) F) = gTwoBasis F k := by
  rw [gTwoBas, Module.Basis.coe_ofEquivFun]
  change ∑ k', (Pi.single k (1 : F) : Fin 14 → F) k' • gTwoBasis F k' = _
  simp [Pi.single_apply]

/-- The coordinates in the basis of `G₂` are entries of the matrix. -/
theorem gTwoBas_repr (X : gTwo F) (j : Fin 14) :
    (gTwoBas F).repr X j = (X : Matrix (Fin 7) (Fin 7) F) (gTwoRow j).1.1 (gTwoRow j).1.2 :=
  rfl

/-- The action of the basis of `G₂` on the basis of `k⁷` is given by the table
`gTwoActTable`. -/
theorem gTwoAct_gTwoBas (k : Fin 14) (m : Fin 7) :
    gTwoAct F (gTwoBas F k) (Pi.basisFun F (Fin 7) m) =
      comb (extend (Pi.basisFun F (Fin 7))) (gTwoActTable k m) := by
  refine eq_comb_of_repr _ _ _ fun a => ?_
  rw [Pi.basisFun_repr, coeff_gTwoActTable, gTwoAct_apply, coe_gTwoBas, Pi.basisFun_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, gTwoBasis_apply]

/-- The brackets of the basis of `G₂` are given by the table `gTwoLieTable`. -/
theorem gTwoBas_lie (k l : Fin 14) :
    ⁅gTwoBas F k, gTwoBas F l⁆ = comb (extend (gTwoBas F)) (gTwoLieTable k l) := by
  have h7 : ∀ k : Fin 14, (gTwoActList.getD k []).length ≤ 7 := by decide
  have h (k : Fin 14) (j : ℕ) : gTwoAct F (gTwoBas F k) (extend (Pi.basisFun F (Fin 7)) j) =
      comb (extend (Pi.basisFun F (Fin 7))) (gTwoActTable k j) := by
    by_cases hj : j < 7
    · exact (congrArg _ (extend_val _ ⟨j, hj⟩)).trans (gTwoAct_gTwoBas F k ⟨j, hj⟩)
    · rw [extend_of_le _ (Nat.not_lt.1 hj), map_zero, gTwoActTable,
        List.getD_eq_default _ _ ((h7 k).trans (Nat.not_lt.1 hj)), comb_nil]
  have h2 (k l : Fin 14) (a b : Fin 7) :
      gTwoAct F (gTwoBas F k) (gTwoAct F (gTwoBas F l) (Pi.basisFun F (Fin 7) b)) a =
        (coeff (adList gTwoActTable k (gTwoActTable l b)) a : F) := by
    rw [gTwoAct_gTwoBas]
    have h3 := map_comb_adList (gTwoAct F (gTwoBas F k)).toAddMonoidHom _ gTwoActTable k (h k)
      (gTwoActTable l b)
    rw [← coord_comb (Pi.basisFun F (Fin 7)) a, ← h3]
    rfl
  refine eq_comb_of_repr _ _ _ fun j => ?_
  rw [coeff_gTwoLieTable, Int.cast_sub, ← h2, ← h2, ← Pi.sub_apply, ← gTwoAct_lie, gTwoBas_repr,
    gTwoAct_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The pairing of the basis of `k⁷` with values in `G₂` is given by the table
`gTwoPairTable`. -/
theorem gTwoPair_basisFun (m m' : Fin 7) :
    gTwoPair F (Pi.basisFun F (Fin 7) m) (Pi.basisFun F (Fin 7) m') =
      comb (extend (gTwoBas F)) (gTwoPairTable m m') := by
  refine eq_comb_of_repr _ _ _ fun j => ?_
  rw [gTwoBas_repr, coeff_gTwoPairTable, Pi.basisFun_apply, Pi.basisFun_apply]
  change octDerivation (Pi.single m (1 : F)) (Pi.single m' 1) _ _ = _
  rw [octDerivation_single, octDMat_apply]

omit [CharZero F] in
/-- The basis of `k⁷` is orthonormal for the dot product. -/
theorem dotProduct_basisFun (m m' : Fin 7) :
    dotProductBilin F F (Pi.basisFun F (Fin 7) m) (Pi.basisFun F (Fin 7) m') =
      if m = m' then 1 else 0 := by
  rw [dotProductBilin_apply_apply, Pi.basisFun_apply, Pi.basisFun_apply, single_dotProduct,
    one_mul, Pi.single_apply]

/-- The combinations of `gTwoDualTable` pair to `24` or `0` with the basis of `G₂`, for `-2`
times the trace form. -/
theorem traceFormOn_gTwoBas (k l : Fin 14) :
    -2 * traceFormOn (gTwo F) (gTwoBas F l) (comb (extend (gTwoBas F)) (gTwoDualTable k)) =
      if l = k then 24 else 0 := by
  have h1 (a b : Fin 7) : ((gTwoPair F (Pi.basisFun F (Fin 7) a) (Pi.basisFun F (Fin 7) b) :
      gTwo F) : Matrix (Fin 7) (Fin 7) F) = octDMat F a b := by
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    exact octDerivation_single a b
  rw [gTwoDualTable, Fin.ofNat_val_eq_self, comb_map_mul, ← gTwoPair_basisFun, map_zsmul,
    traceFormOn_apply, h1, trace_mul_octDMat (coe_mem_gTwoSubmodule _), coe_gTwoBas,
    gTwoBasis_apply, gTwoBasisZ_transpose, gTwoBasisZ_coord]
  split_ifs <;> norm_num

end Basis

end GThreeTable

end LieSuperalgebraB
