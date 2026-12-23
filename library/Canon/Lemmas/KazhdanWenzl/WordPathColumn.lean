/-
The path element of the column tableau at a root of unity is the sign element.
-/
import Canon.Lemmas.Hecke.Seminormal.ColumnTableau
import Canon.Lemmas.KazhdanWenzl.AlcovePath
import Canon.Lemmas.KazhdanWenzl.ColumnShape
import Canon.Lemmas.KazhdanWenzl.DetLineRoot
import Canon.Lemmas.KazhdanWenzl.WordPathContinuity
import Canon.Lemmas.KazhdanWenzl.WordPathGeneric

/-!
# The path element of the column tableau

Let `t` be a unit of a field whose order is larger than `m`. The column tableau with `m ≤ n`
cells is regular at `t` for `n` rows (`HeckeAlgebraB.ContentRep.isRegular_column`): at the step
from `j` to `j + 1` cells the only other cell that can be added lies in the first row, and the
quantum integers of the two contents differ by a unit multiple of `[j + 1]`. The path element
of the column tableau with two cells is the antisymmetrizer `(t - T) / (1 + t)` of the Hecke
algebra on two strands (`QuantumGroup.OqSL.pathElt_column_two`, `t = q ^ 2`, over every field).

Over `ℂ`, for a unit `q` with the order of `q ^ 2` larger than `n`, the path element of the
column tableau with `n` cells is the sign element of the Hecke algebra on `n` strands
(`QuantumGroup.OqSL.pathElt_column`): both families act continuously on words at `q`, and at
the admissible parameters both are the diagonal matrix unit of the column tableau. Hence the
endomorphism of the comodule of words of length `n` given by the column tableau is the
determinant functional followed by the determinant vector (`pathIdem_column`). The standard
tableau of a path of alcove diagrams to a column is the column tableau
(`KazhdanWenzl.Alc.pathStd_colLabel`).
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram CategoryTheory Polynomial

namespace YoungDiagram

namespace Std

/-- The rows of the shape of the column tableau with `m` cells: one cell in each of the first
`m` rows. -/
theorem rowLen_shape_column (m i : ℕ) : (column m).shape.rowLen i = if i < m then 1 else 0 := by
  have h0 : 0 < (column m).shape.rowLen i ↔ i < m := by
    rw [← mem_iff_lt_rowLen, mem_shape_column]
    simp
  have h1 : ¬ 1 < (column m).shape.rowLen i := by
    rw [← mem_iff_lt_rowLen, mem_shape_column]
    simp
  split_ifs with h
  · have := h0.2 h
    omega
  · have := mt h0.1 h
    omega

/-- The truncation of the column tableau is the column tableau. -/
theorem trunc_column (m : ℕ) : (column (m + 1)).trunc = column m :=
  Std.ext fun _ => rfl

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

variable {k : Type*} [Field k]

/-- The quantum integer `[d]` at a unit `t` of a field does not vanish when `d ≠ 0` and `|d|` is
less than the order of `t`. -/
theorem qnum_ne_zero_of_natAbs_lt_orderOf (t : kˣ) {d : ℤ} (hd : d ≠ 0)
    (h : d.natAbs < orderOf t) : qnum t d ≠ 0 := by
  intro h0
  have h1 := sub_one_mul_qnum t d
  rw [h0, mul_zero] at h1
  have h2 : t ^ d = 1 := by
    ext
    exact (sub_eq_zero.1 h1.symm)
  have h3 := Int.natAbs_dvd_natAbs.2 ((orderOf_dvd_iff_zpow_eq_one).2 h2)
  rw [Int.natAbs_natCast] at h3
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hd) h3) (by omega)

/-- The column tableau with `m ≤ n` cells is regular at a unit `t` of a field, for `n` rows,
when the order of `t` is larger than `m`. -/
theorem isRegular_column (t : kˣ) (n : ℕ) :
    ∀ m : ℕ, m ≤ n → m < orderOf t → IsRegular t n (Std.column m)
  | 0, _, _ => isRegular_zero t n _
  | m + 1, hm, ho => by
    rw [isRegular_succ_iff, Std.trunc_column, Std.column_content]
    refine ⟨isRegular_column t n m (by omega) (by omega), ?_, ?_⟩
    · rw [mem_addContents]
      refine ⟨m, by omega, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · exact Or.inl h
        · right
          rw [Std.rowLen_shape_column, Std.rowLen_shape_column, if_neg (lt_irrefl m),
            if_pos (by omega)]
          exact Nat.one_pos
      · rw [Std.rowLen_shape_column, if_neg (lt_irrefl m)]
        simp
    · intro c' hc'
      rw [Finset.mem_erase, mem_addContents] at hc'
      obtain ⟨hne, i, -, hcond, rfl⟩ := hc'
      rw [qnum_sub_qnum]
      refine (isUnit_zp t _).mul (IsUnit.mk0 _ ?_)
      have hval : ((Fin.last m : Fin (m + 1)) : ℕ) = m := rfl
      rw [hval] at hne ⊢
      rw [Std.rowLen_shape_column] at hne ⊢
      rcases hcond with rfl | hlt
      · refine qnum_ne_zero_of_natAbs_lt_orderOf t ?_ ?_
        · intro h0
          exact hne (by linarith)
        · split_ifs <;> push_cast <;> omega
      · exfalso
        rw [Std.rowLen_shape_column, Std.rowLen_shape_column] at hlt
        apply hne
        split_ifs at hlt ⊢ with h1 h2 <;> omega

/-- The contents of the cells in the first `n ≥ 2` rows that can be added to one cell: `1` in
the first row and `-1` in the second. -/
theorem addContents_shape_column_one {n : ℕ} (hn : 2 ≤ n) :
    addContents n (Std.column 1).shape = {1, -1} := by
  ext c
  rw [mem_addContents, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, -, hi, rfl⟩
    rw [Std.rowLen_shape_column] at hi ⊢
    rcases hi with rfl | hi
    · left
      simp
    · rw [Std.rowLen_shape_column] at hi
      right
      split_ifs at hi ⊢ with h1 h2 <;> omega
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, Or.inl rfl, by rw [Std.rowLen_shape_column]; simp⟩
    · refine ⟨1, by omega, Or.inr ?_, ?_⟩
      · rw [Std.rowLen_shape_column, Std.rowLen_shape_column]
        simp
      · rw [Std.rowLen_shape_column]
        simp

end ContentRep

end HeckeAlgebraB

namespace QuantumGroup

namespace OqSL

variable {k : Type*} [Field k] (q : kˣ)

/-- The path element of the column tableau with one cell is `1`. -/
theorem pathElt_column_one (n : ℕ) : pathElt q n 1 (Std.column 1) = 1 := by
  have h : (addContents n (Std.column 0).shape).erase ((Std.column 1).content (Fin.last 0)) =
      ∅ := by
    ext c
    rw [Finset.mem_erase, mem_addContents, Std.column_content]
    simp only [Finset.notMem_empty, iff_false, not_and]
    rintro hc ⟨i, -, hi, rfl⟩
    rw [Std.rowLen_shape_column] at hi
    rcases hi with rfl | hi
    · rw [Std.rowLen_shape_column] at hc
      simp at hc
    · rw [Std.rowLen_shape_column] at hi
      simp at hi
  rw [pathElt_succ, Std.trunc_column, pathElt_zero, map_one, one_mul, lagPoly, h,
    Finset.prod_empty, map_one]

/-- The path element of the column tableau with two cells, for `n ≥ 2` rows, is the
antisymmetrizer `(t - T) / (1 + t)` of the Hecke algebra on two strands, `t = q ^ 2`. -/
theorem pathElt_column_two {n : ℕ} (hn : 2 ≤ n) :
    pathElt q n 2 (Std.column 2) = (1 + (q : k) ^ 2)⁻¹ • ((q : k) ^ 2 • 1 -
      T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := 2) ⟨0, by omega⟩) := by
  have he : ({1, -1} : Finset ℤ).erase ((Std.column 2).content (Fin.last 1)) = {1} := by
    rw [Std.column_content]
    decide
  have hc : (Std.column 2).content (Fin.last 1) = -((1 : ℕ) : ℤ) := by
    rw [Std.column_content]
    rfl
  have hj : pathJm q 2 1 = ((q : k) ^ 2)⁻¹ •
      T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := 2) ⟨0, by omega⟩ := by
    rw [pathJm, jm_succ, jm_zero, mul_zero, zero_mul, zero_add, genN_of_lt _ _ (by omega)]
    simp
  have hz : zp (q ^ 2) (-((1 : ℕ) : ℤ)) = ((q : k) ^ 2)⁻¹ := by
    simp [zp]
  have ht : (q : k) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  have ha : (-(((q : k) ^ 2)⁻¹ * 1) - 1)⁻¹ = -((1 + (q : k) ^ 2)⁻¹ * (q : k) ^ 2) := by
    have h1 : -(((q : k) ^ 2)⁻¹ * 1) - 1 = -((1 + (q : k) ^ 2) * ((q : k) ^ 2)⁻¹) := by
      field_simp
      ring
    rw [h1, inv_neg, mul_inv, inv_inv]
  have h2 : -((1 + (q : k) ^ 2)⁻¹ * (q : k) ^ 2) * ((q : k) ^ 2)⁻¹ = -(1 + (q : k) ^ 2)⁻¹ := by
    rw [neg_mul, mul_assoc, mul_inv_cancel₀ ht, mul_one]
  rw [pathElt_succ, Std.trunc_column, pathElt_column_one, map_one, one_mul, lagPoly,
    addContents_shape_column_one hn, he, Finset.prod_singleton, hc, qnum_neg_natCast, qnum_one,
    map_mul, aeval_C, map_sub, aeval_X, aeval_C, hj, Ring.inverse_eq_inv', hz,
    Finset.sum_range_one, pow_zero, ha, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_sub, smul_smul,
    smul_smul, smul_smul, h2, mul_one, neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub]

end OqSL

namespace FRT

variable {n : ℕ}

/-- The sign coefficient of a word is a continuous function of the parameter. -/
theorem continuous_signCoeff (w : Fin n → Fin n) :
    Continuous fun q : ℂˣ => signCoeff q w := by
  by_cases hw : Function.Injective w
  · simp only [signCoeff_of_injective _ hw]
    exact (continuous_neg.comp (Units.continuous_val.comp continuous_inv)).pow _
  · simp only [signCoeff_of_not_injective _ hw]
    exact continuous_const

/-- The family of the sign elements acts continuously on words at every parameter at which the
sign functional does not vanish on the sign vector. -/
theorem wordContinuousAt_signElt (n : ℕ) {q₀ : ℂˣ} (hN : signFn q₀ n (signVec q₀ n) ≠ 0) :
    OqSL.WordContinuousAt n (fun q : ℂˣ => signElt q n) q₀ := by
  intro J L
  have h : ∀ q : ℂˣ, OqSL.wordRep q n n (signElt q n) (Finsupp.single J 1) L =
      signCoeff q J / (∑ w : Fin n → Fin n, signCoeff q w ^ 2) * signCoeff q L := by
    intro q
    rw [wordRep_signElt, Finsupp.smul_apply, signVec_apply, smul_eq_mul, signFn_signVec]
    congr 2
    exact signFn_bas q J
  simp only [h]
  refine ContinuousAt.mul (ContinuousAt.div (continuous_signCoeff J).continuousAt
    (continuous_finsetSum _ fun w _ => (continuous_signCoeff w).pow 2).continuousAt ?_)
    (continuous_signCoeff L).continuousAt
  rw [← signFn_signVec]
  exact hN

end FRT

namespace OqSL

variable {q : ℂˣ} {n : ℕ}

/-- **The path element of the column tableau is the sign element.** For a complex unit `q`
with the order of `q ^ 2` larger than `n`, the path element of the column tableau with `n`
cells is the sign element of the Hecke algebra on `n` strands. -/
theorem pathElt_column (hnl : n < orderOf (q ^ 2)) :
    pathElt q n n (Std.column n) = FRT.signElt q n := by
  apply FRT.wordRep_injective q n
  have hx : WordContinuousAt n (fun p : ℂˣ => pathElt p n n (Std.column n)) q :=
    wordContinuousAt_pathElt n q (isRegular_column (q ^ 2) n n le_rfl hnl)
  have hy : WordContinuousAt n (fun p : ℂˣ => FRT.signElt p n) q :=
    FRT.wordContinuousAt_signElt n (FRT.signFn_signVec_ne_zero_of_lt_orderOf q hnl)
  exact hx.wordRep_eq hy fun p hp => by
    rw [wordRep_pathElt_eq_matUnit p n hp (Std.column n) (colLen_shape_column_le n),
      ← FRT.signIdem_eq_signElt p hp]
    rfl

/-- For a complex unit `q` with the order of `q ^ 2` larger than `n`, the endomorphism of the
comodule of words of length `n` given by the column tableau is the determinant functional
followed by the determinant vector. -/
theorem pathIdem_column (hnl : n < orderOf (q ^ 2)) :
    pathIdem q n n (Std.column n) = detOut q n ≫ detIn q n := by
  rw [detOut_detIn_eq, pathIdem, pathElt_column hnl]

end OqSL

end QuantumGroup

namespace KazhdanWenzl

namespace Alc

/-- The standard tableau of a path of alcove diagrams to the column with `j` cells is the
column tableau. -/
theorem pathStd_colLabel {n l : ℕ} (hl : n < l) {j : ℕ} (hj : j ≤ n)
    (s : PieriPath (Alc.edge n l) j (colLabel n l hl hj)) : pathStd n l s = Std.column j := by
  refine Std.eq_column_of_shape_eq ?_
  rw [shape_pathStd]
  ext x
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, colLabel_cells, Std.mem_shape_column]

end Alc

end KazhdanWenzl
