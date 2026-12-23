/-
The sign idempotent of the Hecke algebra with an admissible parameter.
-/
import Canon.Lemmas.Hecke.Seminormal.Matrix

/-!
# The sign idempotent of the Hecke algebra

For an admissible parameter `t`, the Hecke algebra on `n` strands with relation
`(T - t) (T + 1) = 0` contains an idempotent on which every generator acts by `-1` from both
sides: the diagonal matrix unit of the standard tableau with all cells in one column
(`YoungDiagram.Std.column`), which is `HeckeAlgebraB.ContentRep.signIdem`.

* `HeckeAlgebraB.ContentRep.seminormalRep_signIdem`: its seminormal matrix is the matrix unit
  at the column tableau;
* `HeckeAlgebraB.ContentRep.isIdempotentElem_signIdem`, `T_mul_signIdem`, `signIdem_mul_T`:
  it is an idempotent, and `T i * signIdem = -signIdem = signIdem * T i`.
-/

namespace YoungDiagram

namespace Std

/-- The standard tableau with `n` cells in one column: the entry `j + 1` lies in the row `j`
of the column `0`. -/
def column (n : ℕ) : Std n where
  box := fun j => (j.val, 0)
  isStdSeq := by
    refine ⟨fun i j h => Fin.ext (congrArg Prod.fst h), fun j hj => ?_,
      fun j hj => absurd hj (lt_irrefl 0)⟩
    have hj' : 0 < j.val := hj
    exact ⟨⟨j.val - 1, by omega⟩, by rw [Fin.lt_def]; simp only; omega, rfl⟩

@[simp]
theorem column_box (n : ℕ) (j : Fin n) : (column n).box j = (j.val, 0) := rfl

/-- The content of the cell of the entry `j + 1` of the column tableau is `-j`. -/
@[simp]
theorem column_content (n : ℕ) (j : Fin n) : (column n).content j = -(j.val : ℤ) := by
  simp [content]

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}

/-- The sign idempotent of the Hecke algebra on `n` strands with an admissible parameter: the
diagonal matrix unit of the standard tableau with all cells in one column. -/
noncomputable def signIdem (ht : Admissible t) (n : ℕ) : HeckeAlgebraB R ((t : R) - 1) t n :=
  matUnit ht (Std.column n) (Std.column n)

/-- The seminormal matrix of the sign idempotent is the matrix unit at the column tableau. -/
theorem seminormalRep_signIdem (ht : Admissible t) (n : ℕ) :
    seminormalRep ht n (signIdem ht n) = Matrix.single (Std.column n) (Std.column n) 1 :=
  seminormalRep_matUnit ht rfl

/-- The sign idempotent is an idempotent. -/
theorem isIdempotentElem_signIdem (ht : Admissible t) (n : ℕ) :
    IsIdempotentElem (signIdem ht n) := by
  unfold IsIdempotentElem signIdem
  rw [matUnit_mul_matUnit ht rfl rfl, if_pos rfl]

theorem column_content_posR_sub_posL (i : Fin (n - 1)) :
    (Std.column n).content (posR i) - (Std.column n).content (posL i) = -1 := by
  rw [Std.column_content, Std.column_content]
  simp only [posR, posL]
  push_cast
  exact sub_eq_iff_eq_add'.2 (neg_add _ _)

/-- Every generator acts by `-1` on the sign idempotent from the left. -/
theorem T_mul_signIdem (ht : Admissible t) (i : Fin (n - 1)) :
    T ((t : R) - 1) (t : R) i * signIdem ht n = -signIdem ht n := by
  classical
  apply seminormalRep_injective ht n
  rw [map_mul, map_neg, seminormalRep_signIdem]
  ext U V
  rw [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_eq_single (Std.column n)]
  · rw [seminormalRep_T_apply, column_content_posR_sub_posL, diagC_neg_one ht,
      offC_of_not_le t (by norm_num), ite_self, add_zero, Matrix.single_apply, Matrix.single_apply]
    by_cases hU : Std.column n = U
    · subst hU
      rw [if_pos rfl]
      by_cases hV : Std.column n = V
      · rw [if_pos ⟨rfl, hV⟩, mul_one]
      · rw [if_neg fun h => hV h.2, mul_zero, neg_zero]
    · have hU' : ¬ (Std.column n = U ∧ Std.column n = V) := fun h => hU h.1
      rw [if_neg hU, zero_mul, if_neg hU', neg_zero]
  · intro W _ hW
    rw [Matrix.single_apply, if_neg fun h => hW h.1.symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every generator acts by `-1` on the sign idempotent from the right. -/
theorem signIdem_mul_T (ht : Admissible t) (i : Fin (n - 1)) :
    signIdem ht n * T ((t : R) - 1) (t : R) i = -signIdem ht n := by
  classical
  apply seminormalRep_injective ht n
  rw [map_mul, map_neg, seminormalRep_signIdem]
  ext U V
  rw [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_eq_single (Std.column n)]
  · by_cases hU : Std.column n = U
    · subst hU
      rw [Matrix.single_apply_same, one_mul, seminormalRep_T_apply]
      by_cases hV : V = Std.column n
      · subst hV
        rw [if_pos rfl, column_content_posR_sub_posL, diagC_neg_one ht,
          offC_of_not_le t (by norm_num), ite_self, add_zero, Matrix.single_apply_same]
      · rw [if_neg hV, zero_add, Matrix.single_apply,
          if_neg (fun h : Std.column n = Std.column n ∧ Std.column n = V => hV h.2.symm),
          neg_zero]
        split_ifs with hc
        · have h1 := congrFun hc (posL i)
          have h2 := congrFun hc (posR i)
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
          have h3 := column_content_posR_sub_posL (n := n) i
          refine offC_of_not_le t ?_
          rw [h1, h2, show (Std.column n).content (posL i) - (Std.column n).content (posR i) = 1
            by linarith]
          norm_num
        · rfl
    · rw [Matrix.single_apply, if_neg (fun h : Std.column n = U ∧ _ => hU h.1), zero_mul,
        Matrix.single_apply, if_neg (fun h : Std.column n = U ∧ _ => hU h.1), neg_zero]
  · intro W _ hW
    rw [Matrix.single_apply, if_neg fun h => hW h.2.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ContentRep

end HeckeAlgebraB
