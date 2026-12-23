import Canon.Lemmas.KazhdanWenzl.WordPathElement
import Canon.Lemmas.Hecke.TensorShapes
import Canon.Lemmas.Young.LastCell

/-!
# Path elements at admissible parameters

At an admissible parameter the path element of a standard tableau with at most `n` rows acts on
the words in `n` letters as the diagonal matrix unit of the tableau.

* `YoungDiagram.Std.content_last_mem_addContents`: the content of the last cell of a standard
  tableau with at most `n` rows is one of the contents of the cells in the first `n` rows that
  can be added to the shape of its truncation.
* `HeckeAlgebraB.ContentRep.matUnit_mul_aeval_jm`: a polynomial in a Jucys–Murphy element
  multiplies a diagonal matrix unit by its value at the quantum integer of the content.
* `QuantumGroup.OqSL.wordRep_pathElt_eq_matUnit`: the comparison on words.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial

namespace YoungDiagram

namespace Std

variable {m : ℕ}

/-- The content of the last cell of a standard tableau with at most `n` rows is one of the
contents of the cells in the first `n` rows that can be added to the shape of its
truncation. -/
theorem content_last_mem_addContents {n : ℕ} (T : Std (m + 1)) (hT : T.shape.colLen 0 ≤ n) :
    T.content (Fin.last m) ∈ addContents n T.trunc.shape := by
  have hb : T.box (Fin.last m) ∈ T.shape := mem_shape.2 ⟨_, rfl⟩
  have hnb : T.box (Fin.last m) ∉ T.trunc.shape := T.box_last_notMem_shape_trunc
  have hmem : ∀ x : ℕ × ℕ, x ∈ T.shape → x ≠ T.box (Fin.last m) → x ∈ T.trunc.shape := by
    intro x hx hne
    have h := T.cells_shape_eq_insert
    have hx' : x ∈ T.shape.cells := hx
    rw [h, Finset.mem_insert] at hx'
    exact hx'.resolve_left hne
  rcases hij : T.box (Fin.last m) with ⟨i, j⟩
  rw [hij] at hb hnb hmem
  have hrow : T.trunc.shape.rowLen i = j := by
    apply le_antisymm
    · by_contra h
      exact hnb (mem_iff_lt_rowLen.2 (not_le.1 h))
    · by_contra h
      rw [not_le] at h
      have h1 : (i, T.trunc.shape.rowLen i) ∈ T.trunc.shape :=
        hmem _ (T.shape.up_left_mem le_rfl h.le hb) (by
          intro he
          have := congrArg Prod.snd he
          simp only at this
          omega)
      exact lt_irrefl _ (mem_iff_lt_rowLen.1 h1)
  refine mem_addContents.2 ⟨i, ?_, ?_, ?_⟩
  · have h0 : (i, 0) ∈ T.shape := T.shape.up_left_mem le_rfl (Nat.zero_le j) hb
    exact lt_of_lt_of_le (mem_iff_lt_colLen.1 h0) hT
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : (i - 1, j) ∈ T.trunc.shape :=
        hmem _ (T.shape.up_left_mem (Nat.sub_le i 1) le_rfl hb) (by
          intro he
          have := congrArg Prod.fst he
          simp only at this
          omega)
      rw [hrow]
      exact mem_iff_lt_rowLen.1 h1
  · rw [hrow]
    simp [content, hij]

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace TensorRep

variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I]

/-- Two elements that act in the same way on words act in the same way on the words that are
one letter longer, after inclusion. -/
theorem rep_incl_congr (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} {x y : HeckeAlgebraB R (q - 1) q n}
    (h : rep q s c hs hc n x = rep q s c hs hc n y) :
    rep q s c hs hc (n + 1) (incl (q - 1) q (Nat.le_succ n) x) =
      rep q s c hs hc (n + 1) (incl (q - 1) q (Nat.le_succ n) y) := by
  apply hom_ext_bas
  intro f
  rw [← Fin.snoc_init_self f, ← app_bas, rep_incl_app, rep_incl_app, h]

end TensorRep

namespace ContentRep

variable {R : Type*} [CommRing R] {t : Rˣ} {m : ℕ}

/-- A polynomial in a Jucys–Murphy element multiplies the diagonal matrix unit of a standard
tableau by its value at the quantum integer of the content of the corresponding cell. -/
theorem matUnit_mul_aeval_jm (ht : Admissible t) (T : Std m) (j : Fin m) (p : R[X]) :
    matUnit ht T T * aeval (jm t m j.val) p =
      p.eval (qnum t (T.content j)) • matUnit ht T T := by
  classical
  apply seminormalRep_injective ht m
  rw [map_mul, map_smul, seminormalRep_matUnit ht rfl, ← aeval_algHom_apply,
    seminormalRep_jm]
  have h1 : aeval (Matrix.diagonal fun U : Std m => qnum t (U.content j)) p =
      Matrix.diagonal fun U : Std m => p.eval (qnum t (U.content j)) := by
    have h2 := aeval_algHom_apply (Matrix.diagonalAlgHom R (n := Std m) (α := R))
      (fun U : Std m => qnum t (U.content j)) p
    rw [Matrix.diagonalAlgHom_apply, Matrix.diagonalAlgHom_apply] at h2
    rw [h2]
    congr 1
    funext U
    have h3 := aeval_algHom_apply (Pi.evalAlgHom R (fun _ : Std m => R) U)
      (fun U : Std m => qnum t (U.content j)) p
    simp only [Pi.evalAlgHom_apply] at h3
    rw [← h3, coe_aeval_eq_eval]
  rw [h1]
  ext U V
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hV : T = V
  · subst hV
    rw [mul_comm]
  · rw [Matrix.single_apply, if_neg (fun h => hV h.2), zero_mul, mul_zero]

end ContentRep

end HeckeAlgebraB

namespace QuantumGroup

namespace OqSL

variable {k : Type*} [Field k] (q : kˣ) (n : ℕ)

/-- At an admissible parameter the element of a standard tableau with at most `n` rows acts on
the words in `n` letters as the diagonal matrix unit of the tableau. -/
theorem wordRep_pathElt_eq_matUnit (ht : Admissible (q ^ 2)) :
    ∀ {m : ℕ} (S : Std m), S.shape.colLen 0 ≤ n →
      wordRep q n m (pathElt q n m S) = wordRep q n m (matUnit ht S S) := by
  classical
  intro m
  induction m with
  | zero =>
    intro S _
    have h1 := sum_matUnit_self ht 0
    rw [Fintype.sum_unique] at h1
    rw [pathElt_zero, Subsingleton.elim S default, h1]
  | succ m ih =>
    intro S hS
    have hS' : S.trunc.shape.colLen 0 ≤ n := le_trans S.colLen_shape_trunc_le hS
    rw [pathElt_succ, map_mul]
    have h1 : wordRep q n (m + 1) (incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m)
          (pathElt q n m S.trunc)) =
        wordRep q n (m + 1) (incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m)
          (matUnit ht S.trunc S.trunc)) :=
      TensorRep.rep_incl_congr _ _ _ _ _ (ih S.trunc hS')
    rw [h1, ← map_mul]
    have h2 : incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m)
          (matUnit ht S.trunc S.trunc) *
          aeval (pathJm q (m + 1) m) (lagPoly (q ^ 2) n S.trunc.shape (S.content (Fin.last m))) =
        ∑ T ∈ (Finset.univ : Finset (Std (m + 1))).filter (fun T => T.trunc = S.trunc),
          (lagPoly (q ^ 2) n S.trunc.shape (S.content (Fin.last m))).eval
            (qnum (q ^ 2) (T.content (Fin.last m))) • matUnit ht T T := by
      have h3 := incl_matUnit_self ht S.trunc
      rw [show incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m)
          (matUnit ht S.trunc S.trunc) = _ from h3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      exact matUnit_mul_aeval_jm ht T (Fin.last m) _
    rw [h2, map_sum]
    rw [Finset.sum_eq_single S]
    · have h4 : (lagPoly (q ^ 2) n S.trunc.shape (S.content (Fin.last m))).eval
          (qnum (q ^ 2) (S.content (Fin.last m))) = 1 := by
        rw [lagPoly, eval_prod]
        refine Finset.prod_eq_one fun c' hc' => ?_
        rw [eval_mul, eval_C, eval_sub, eval_X, eval_C]
        exact Ring.inverse_mul_cancel _ (ht.isUnit_qnum_sub (Finset.ne_of_mem_erase hc').symm)
      rw [h4, one_smul]
    · intro T hT hTS
      rw [Finset.mem_filter] at hT
      rw [map_smul]
      by_cases hrows : T.shape.colLen 0 ≤ n
      · have h5 : (lagPoly (q ^ 2) n S.trunc.shape (S.content (Fin.last m))).eval
            (qnum (q ^ 2) (T.content (Fin.last m))) = 0 := by
          rw [lagPoly, eval_prod]
          refine Finset.prod_eq_zero (i := T.content (Fin.last m)) ?_ ?_
          · refine Finset.mem_erase.2 ⟨fun hc => hTS ?_, ?_⟩
            · exact Std.ext_trunc_content hT.2 hc
            · rw [← hT.2]
              exact T.content_last_mem_addContents hrows
          · rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, sub_self, mul_zero]
        rw [h5, zero_smul]
      · have h6 : wordRep q n (m + 1) (matUnit ht T T) = 0 :=
          rep_matUnit_eq_zero ht (q : k) (by rw [Units.val_pow_eq_pow_val, pow_two])
            (Fintype.card_fin n).le T T (not_le.1 hrows)
        rw [h6, smul_zero]
    · intro hS2
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ S, (rfl : S.trunc = S.trunc)⟩) hS2

end OqSL

end QuantumGroup
