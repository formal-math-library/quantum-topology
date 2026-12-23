import Canon.Lemmas.LieSuper.PlaneForm
import Canon.Lemmas.LieSuper.Ladder.Table

/-!
# Structure constants of the Lie superalgebra `F(4)`

The Lie superalgebra `F(4)` of `LieSuperalgebraB.fFour` is made of `sl(2)`, `so(7)` and the
spinors of `so(7)`.  This file gives a basis of `so(7)`, the matrices `2 (E_jk - E_kj)` for
`j < k` in lexicographic order, and lists of integers that describe in this basis and in the
standard basis of the spinors the bracket of `so(7)`, its action on the spinors, the pairing of
two spinors and the trace form.

## Main definitions

* `LieSuperalgebraB.FFourData.soSevenBasis`: the basis `2 (E_jk - E_kj)` of `so(7)`.
* `LieSuperalgebraB.FFourData.bracketList`, `LieSuperalgebraB.FFourData.actList`,
  `LieSuperalgebraB.FFourData.pairList`: the lists.

## Main results

* `LieSuperalgebraB.FFourData.lie_soSevenBasis`: the brackets of the basis of `so(7)`.
* `LieSuperalgebraB.FFourData.spinAct_soSevenBasis`: the action of the basis on the spinors.
* `LieSuperalgebraB.FFourData.spinPair_basisFun`: the pairing of two basis spinors.
* `LieSuperalgebraB.FFourData.traceFormOn_soSevenBasis`: the trace form on the basis.
-/

namespace LieSuperalgebraB

namespace FFourData

open Matrix LieAlgebra.Orthogonal LadderTable

attribute [local instance] LieRing.ofAssociativeRing

/-! ### The pairs of indices -/

/-- The number of the pair `a < b` among the `21` pairs of indices below `7`, in lexicographic
order. -/
def pairIdx (a b : Fin 7) : Fin 21 :=
  ⟨(a.val * (13 - a.val) / 2 + (b.val - a.val - 1)) % 21, Nat.mod_lt _ (by norm_num)⟩

/-- The pair of indices with a given number. -/
def pairRow : Fin 21 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

/-- The first index of a pair is below the second. -/
theorem pairRow_lt : ∀ p : Fin 21, (pairRow p).1 < (pairRow p).2 := by decide

/-- The number of the pair with the number `p` is `p`. -/
theorem pairIdx_pairRow : ∀ p : Fin 21, pairIdx (pairRow p).1 (pairRow p).2 = p := by decide

/-- The pair with the number of `a < b` is `(a, b)`. -/
theorem pairRow_pairIdx : ∀ a b : Fin 7, a < b → pairRow (pairIdx a b) = (a, b) := by decide

/-! ### The tables -/

/-- The coordinates of `2 c (E_ab - E_ba)` in the basis of `so(7)`. -/
def soList (c : ℤ) (a b : Fin 7) : List (ℕ × ℤ) :=
  if a < b then [(pairIdx a b, c)] else if b < a then [(pairIdx b a, -c)] else []

/-- The coordinates of the bracket of the members `2 (E_ij - E_ji)` and `2 (E_i'j' - E_j'i')` of
the basis of `so(7)`, where `(i, j) = p` and `(i', j') = q`. -/
def bracketPair (p q : Fin 7 × Fin 7) : List (ℕ × ℤ) :=
  (if p.2 = q.1 then soList 2 p.1 q.2 else []) ++ (if p.2 = q.2 then soList 2 q.1 p.1 else []) ++
    (if p.1 = q.1 then soList 2 q.2 p.2 else []) ++ (if p.1 = q.2 then soList 2 p.2 q.1 else [])

/-- The coordinates of the bracket of two members of the basis of `so(7)`. -/
def bracketList (k l : ℕ) : List (ℕ × ℤ) :=
  bracketPair (pairRow (Fin.ofNat 21 k)) (pairRow (Fin.ofNat 21 l))

/-- The coordinates of the image of the basis spinor `m` under the member `2 (E_ij - E_ji)` of the
basis of `so(7)`, where `(i, j) = p`. -/
def actPair (p : Fin 7 × Fin 7) (m : Fin 8) : List (ℕ × ℤ) :=
  [((p.1.succ ^^^ (p.2.succ ^^^ m) : Fin 8),
    -(octSignBit p.1.succ (p.2.succ ^^^ m) * octSignBit p.2.succ m))]

/-- The coordinates of the image of a basis spinor under a member of the basis of `so(7)`. -/
def actList (k m : ℕ) : List (ℕ × ℤ) :=
  actPair (pairRow (Fin.ofNat 21 k)) (Fin.ofNat 8 m)

/-- The coordinates of the pairing of two basis spinors in the basis of `so(7)`: the entries of
`γ_j γ_i` at the pair of spinors, over the pairs `i < j`, without the zeros. -/
def pairList (m m' : ℕ) : List (ℕ × ℤ) :=
  ((List.finRange 21).map fun p : Fin 21 => ((p : ℕ),
    octPair (pairRow p).2 (pairRow p).1 (Fin.ofNat 8 m') (Fin.ofNat 8 m))).filter (·.2 ≠ 0)

/-- The coordinates of `24` times the vector dual to the `k`-th member of the basis of `so(7)`
for `-3` times the trace form: the member itself. -/
def dualList (k : ℕ) : List (ℕ × ℤ) :=
  [(k, 1)]

/-! ### The basis of `so(7)` -/

section Basis

variable (F : Type*) [Field F] [CharZero F]

/-- The coordinates of `so(7)`: half the entries above the diagonal, in lexicographic order. -/
def soSevenEquiv : so (Fin 7) F ≃ₗ[F] (Fin 21 → F) where
  toFun X := fun p => (2 : F)⁻¹ * (X : Matrix (Fin 7) (Fin 7) F) (pairRow p).1 (pairRow p).2
  invFun c := ⟨Matrix.of fun a b => if a < b then 2 * c (pairIdx a b)
      else if b < a then -(2 * c (pairIdx b a)) else 0, (mem_so _ _ _).2 (by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_neg (not_lt_of_gt h), if_pos h, if_pos h]
    · simp
    · rw [if_pos h, if_neg (not_lt_of_gt h), if_pos h, neg_neg])⟩
  left_inv X := by
    have hX : ∀ a b, (X : Matrix (Fin 7) (Fin 7) F) a b = -(X : Matrix (Fin 7) (Fin 7) F) b a :=
      fun a b => by
        have h := congrFun (congrFun (coe_transpose_so X) b) a
        simpa using h
    refine Subtype.ext ?_
    ext a b
    simp only [Matrix.of_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_pos h, pairRow_pairIdx a b h, mul_inv_cancel_left₀ two_ne_zero]
    · rw [if_neg (lt_irrefl a), if_neg (lt_irrefl a)]
      have h2 : (2 : F) * (X : Matrix (Fin 7) (Fin 7) F) a a = 0 := by
        linear_combination hX a a
      exact ((mul_eq_zero.1 h2).resolve_left two_ne_zero).symm
    · rw [if_neg (not_lt_of_gt h), if_pos h, pairRow_pairIdx b a h,
        mul_inv_cancel_left₀ two_ne_zero, ← hX]
  right_inv c := by
    funext p
    simp only [Matrix.of_apply]
    rw [if_pos (pairRow_lt p), pairIdx_pairRow, inv_mul_cancel_left₀ two_ne_zero]
  map_add' X Y := by
    funext p
    simp [mul_add]
  map_smul' r X := by
    funext p
    simp [mul_left_comm]

/-- The basis `2 (E_jk - E_kj)`, `j < k` in lexicographic order, of `so(7)`. -/
noncomputable def soSevenBasis : Module.Basis (Fin 21) F (so (Fin 7) F) :=
  Module.Basis.ofEquivFun (soSevenEquiv F)

/-- The coordinates of an element of `so(7)`. -/
theorem soSevenBasis_repr (X : so (Fin 7) F) (p : Fin 21) : (soSevenBasis F).repr X p =
    (2 : F)⁻¹ * (X : Matrix (Fin 7) (Fin 7) F) (pairRow p).1 (pairRow p).2 :=
  rfl

omit [CharZero F] in
/-- The element `2 (E_ab - E_ba)` of `so(7)`. -/
def soElem (a b : Fin 7) : so (Fin 7) F :=
  ⟨(2 : F) • (Matrix.single a b 1 - Matrix.single b a 1), (mem_so _ _ _).2 (by
    simp [← smul_neg])⟩

/-- The members of the basis of `so(7)`. -/
theorem soSevenBasis_apply (p : Fin 21) :
    soSevenBasis F p = soElem F (pairRow p).1 (pairRow p).2 := by
  have h : ∀ p q : Fin 21, ((pairRow p).1 = (pairRow q).1 ∧ (pairRow p).2 = (pairRow q).2 ↔
      p = q) ∧ ¬((pairRow p).2 = (pairRow q).1 ∧ (pairRow p).1 = (pairRow q).2) := by
    decide +kernel
  refine (soSevenBasis F).ext_elem fun q => ?_
  rw [Module.Basis.repr_self, soSevenBasis_repr, Finsupp.single_apply]
  simp only [soElem, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, (h p q).1,
    (h p q).2, if_false, sub_zero, smul_eq_mul]
  exact (inv_mul_cancel_left₀ two_ne_zero _).symm

/-- The combinations of `soList`. -/
theorem comb_soList (c : ℤ) (a b : Fin 7) :
    comb (extend (soSevenBasis F)) (soList c a b) = (c : F) • soElem F a b := by
  have h (a b : Fin 7) (hab : a < b) : extend (soSevenBasis F) (pairIdx a b) = soElem F a b := by
    rw [extend_val, soSevenBasis_apply, pairRow_pairIdx a b hab]
  rw [soList]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_pos hab, comb_cons, comb_nil, add_zero, h a b hab, Int.cast_smul_eq_zsmul]
  · rw [if_neg (lt_irrefl a), if_neg (lt_irrefl a), comb_nil]
    exact Subtype.ext (by simp [soElem])
  · rw [if_neg (not_lt_of_gt hab), if_pos hab, comb_cons, comb_nil, add_zero, h b a hab,
      ← Int.cast_smul_eq_zsmul F]
    refine Subtype.ext ?_
    simp only [soElem, SetLike.val_smul, Int.cast_neg]
    module

omit [CharZero F] in
/-- The brackets of the elements `2 (E_ab - E_ba)`. -/
theorem lie_soElem (a b c d : Fin 7) : ⁅soElem F a b, soElem F c d⁆ =
    (if b = c then (2 : F) • soElem F a d else 0) + (if b = d then (2 : F) • soElem F c a else 0) +
      (if a = c then (2 : F) • soElem F d b else 0) +
      (if a = d then (2 : F) • soElem F b c else 0) := by
  have h (i j k l : Fin 7) : (Matrix.single i j 1 * Matrix.single k l 1 : Matrix _ _ F) =
      if j = k then Matrix.single i l 1 else 0 := by
    split_ifs with hjk
    · rw [hjk, Matrix.single_mul_single_same, one_mul]
    · exact Matrix.single_mul_single_of_ne _ _ _ _ hjk _
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  simp only [soElem, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h, @eq_comm _ d a,
    @eq_comm _ d b, @eq_comm _ c a, @eq_comm _ c b]
  split_ifs <;> simp only [AddMemClass.coe_add, ZeroMemClass.coe_zero, SetLike.val_smul] <;> module

/-- **The brackets of the basis of `so(7)`**, from the lists. -/
theorem lie_soSevenBasis (k l : Fin 21) :
    ⁅soSevenBasis F k, soSevenBasis F l⁆ = comb (extend (soSevenBasis F)) (bracketList k l) := by
  rw [soSevenBasis_apply, soSevenBasis_apply, lie_soElem, bracketList, bracketPair]
  simp [apply_ite (comb (extend (soSevenBasis F))), comb_soList, add_assoc]

/-- The action of the elements `2 (E_ab - E_ba)` on the spinors. -/
theorem spinAct_soElem {a b : Fin 7} (hab : a ≠ b) (v : Fin 8 → F) :
    spinAct F (soElem F a b) v = -((octGamma F a * octGamma F b) *ᵥ v) := by
  have h1 (a b : Fin 7) : cliffordSum F (Matrix.single a b 1) = octGamma F a * octGamma F b := by
    simp [cliffordSum_apply, Matrix.single_apply, ite_and]
  have h2 := octGamma_mul_add F b a
  rw [if_neg hab.symm, zero_smul, add_eq_zero_iff_eq_neg] at h2
  rw [spinAct_apply, spinMatrix_apply, soElem, map_smul, map_sub, h1, h1, h2, ← neg_mulVec]
  congr 1
  module

/-- **The action of the basis of `so(7)` on the basis spinors**, from the lists. -/
theorem spinAct_soSevenBasis (k : Fin 21) (m : Fin 8) :
    spinAct F (soSevenBasis F k) (Pi.basisFun F (Fin 8) m) =
      comb (extend (Pi.basisFun F (Fin 8))) (actList k m) := by
  rw [soSevenBasis_apply, spinAct_soElem F (ne_of_lt (pairRow_lt k)), Pi.basisFun_apply,
    Matrix.mulVec_single_one, actList, actPair, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self,
    comb_cons, comb_nil, add_zero, extend_val, Pi.basisFun_apply]
  funext r
  rw [Pi.neg_apply, Matrix.col_apply, octGamma_mul_apply, octPair, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **The pairing of two basis spinors**, from the lists. -/
theorem spinPair_basisFun (m m' : Fin 8) :
    spinPair F (Pi.basisFun F (Fin 8) m) (Pi.basisFun F (Fin 8) m') =
      comb (extend (soSevenBasis F)) (pairList m m') := by
  rw [pairList, comb_filter, comb, List.map_map, ← Fin.sum_univ_def]
  refine ((soSevenBasis F).sum_repr _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
  have h := octPair_add_octPair (pairRow p).2 (pairRow p).1 m' m
  rw [if_neg (ne_of_gt (pairRow_lt p)), add_eq_zero_iff_eq_neg'] at h
  simp only [Function.comp_apply, extend_val, Fin.ofNat_val_eq_self, soSevenBasis_repr]
  rw [spinPair_apply, Pi.basisFun_apply, Pi.basisFun_apply, Matrix.mulVec_single_one,
    single_one_dotProduct, Matrix.col_apply, octComm_apply, h, ← Int.cast_smul_eq_zsmul F]
  congr 1
  push_cast
  ring

omit [CharZero F] in
/-- The dot products of the basis spinors. -/
theorem dotProductBilin_basisFun (m m' : Fin 8) :
    dotProductBilin F F (Pi.basisFun F (Fin 8) m) (Pi.basisFun F (Fin 8) m') =
      if m = m' then 1 else 0 := by
  rw [dotProductBilin_apply_apply, Pi.basisFun_apply, Pi.basisFun_apply, single_one_dotProduct,
    Pi.single_apply]

/-- **The trace form on the basis of `so(7)`**: `-3` times the trace form of the `l`-th member
and the combination listed by `dualList k` is `24` for `l = k` and `0` otherwise. -/
theorem traceFormOn_soSevenBasis (k l : Fin 21) :
    (-3 : F) * traceFormOn (so (Fin 7) F) (soSevenBasis F l)
        (comb (extend (soSevenBasis F)) (dualList k)) = if l = k then 24 else 0 := by
  have h1 := congrFun (congrFun (coe_transpose_so (soSevenBasis F l)) (pairRow k).1) (pairRow k).2
  have h2 := soSevenBasis_repr F (soSevenBasis F l) k
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h1
  rw [Module.Basis.repr_self, Finsupp.single_apply, eq_inv_mul_iff_mul_eq₀ two_ne_zero] at h2
  rw [dualList, comb_cons, comb_nil, one_smul, add_zero, extend_val, traceFormOn_apply,
    soSevenBasis_apply F k, soElem, mul_smul_comm, mul_sub, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_single, Matrix.trace_mul_single, h1, ← h2]
  simp
  split_ifs <;> norm_num

end Basis

end FFourData
end LieSuperalgebraB
