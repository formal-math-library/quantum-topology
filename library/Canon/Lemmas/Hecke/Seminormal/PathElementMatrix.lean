/-
The seminormal matrices of the path elements of the Hecke algebra.
-/
import Canon.Lemmas.Hecke.Seminormal.PathEigen

/-!
# The seminormal matrices of the path elements

Let `t` be an admissible unit of a commutative ring. The path element
`HeckeAlgebraB.ContentRep.stdElt t n m S` of a standard tableau `S` is a product of polynomials
in Jucys–Murphy elements, which act by diagonal matrices in the seminormal representation. So
its seminormal matrix is diagonal (`seminormalRep_stdElt_apply_of_ne`), and the entry at a
tableau `V` with at most `n` rows is `1` if `V = S` and `0` otherwise
(`seminormalRep_stdElt_apply_self`): on the representations of the shapes with at most `n` rows,
the path element of `S` is the diagonal matrix unit of `S`. This holds for every standard
tableau `S`.

The file starts with the facts about the last cell of a standard tableau that this needs: it
can be added to the shape of the truncated tableau, its content is one of the contents
`addContents n` of that shape when the tableau has at most `n` rows, and it is determined by
its content.
-/

namespace YoungDiagram

/-- Two different cells that can be added to a Young diagram have different contents. -/
theorem content_ne_of_mem_addableCells {μ : YoungDiagram} {b c : ℕ × ℕ}
    (hb : b ∈ μ.addableCells) (hc : c ∈ μ.addableCells) (h : b ≠ c) :
    (b.2 : ℤ) - (b.1 : ℤ) ≠ (c.2 : ℤ) - (c.1 : ℤ) := by
  rw [mem_addableCells] at hb hc
  intro he
  have key : ∀ x y : ℕ × ℕ, x ∉ μ → (y.1 = 0 ∨ (y.1 - 1, y.2) ∈ μ) → x.1 < y.1 →
      (x.2 : ℤ) - (x.1 : ℤ) = (y.2 : ℤ) - (y.1 : ℤ) → False := by
    intro x y hx hy hlt hxy
    rcases hy with hy | hy
    · omega
    · exact hx (μ.up_left_mem (show x.1 ≤ y.1 - 1 by omega) (show x.2 ≤ y.2 by omega) hy)
  rcases lt_trichotomy b.1 c.1 with hlt | heq | hlt
  · exact key b c hb.1 hc.2.1 hlt he
  · exact h (Prod.ext heq (by omega))
  · exact key c b hc.1 hb.2.1 hlt he.symm

namespace Std

variable {m : ℕ}

/-- The last cell of a standard tableau can be added to the shape of the truncated tableau. -/
theorem box_last_mem_addableCells (T : Std (m + 1)) :
    T.box (Fin.last m) ∈ T.trunc.shape.addableCells := by
  rw [mem_addableCells]
  refine ⟨T.box_last_notMem_shape_trunc, ?_, ?_⟩
  · by_cases h : (T.box (Fin.last m)).1 = 0
    · exact Or.inl h
    · obtain ⟨i, hi, hbox⟩ := T.isStdSeq.2.1 (Fin.last m) (by omega)
      refine Or.inr (mem_shape.2 ⟨⟨i.val, hi⟩, ?_⟩)
      rw [trunc_box, ← hbox]
      rfl
  · by_cases h : (T.box (Fin.last m)).2 = 0
    · exact Or.inl h
    · obtain ⟨i, hi, hbox⟩ := T.isStdSeq.2.2 (Fin.last m) (by omega)
      refine Or.inr (mem_shape.2 ⟨⟨i.val, hi⟩, ?_⟩)
      rw [trunc_box, ← hbox]
      rfl

/-- The cells of a standard tableau with at most `n` rows lie in the first `n` rows. -/
theorem fst_box_lt {n : ℕ} (T : Std m) (h : T.shape.colLen 0 ≤ n) (j : Fin m) :
    (T.box j).1 < n :=
  lt_of_lt_of_le (mem_iff_lt_colLen.1 (T.shape.up_left_mem le_rfl (Nat.zero_le _)
    (mem_shape.2 ⟨j, rfl⟩))) h

/-- The truncation of a standard tableau with at most `n` rows has at most `n` rows. -/
theorem colLen_shape_trunc_le_of_le {n : ℕ} (T : Std (m + 1)) (h : T.shape.colLen 0 ≤ n) :
    T.trunc.shape.colLen 0 ≤ n := by
  by_contra hlt
  have h1 : (n, 0) ∈ T.trunc.shape := mem_iff_lt_colLen.2 (by omega)
  have h2 : (n, 0) ∈ T.shape := T.shape_trunc_covBy.le h1
  have := mem_iff_lt_colLen.1 h2
  omega

/-- The content of the last cell of a standard tableau with at most `n` rows is one of the
contents of the cells in the first `n` rows that can be added to the shape of the truncated
tableau. -/
theorem content_last_mem_addContents_of_le {n : ℕ} (T : Std (m + 1))
    (h : T.shape.colLen 0 ≤ n) :
    T.content (Fin.last m) ∈ HeckeAlgebraB.ContentRep.addContents n T.trunc.shape := by
  have hb := mem_addableCells.1 T.box_last_mem_addableCells
  have h1 : ¬ (T.box (Fin.last m)).2 < T.trunc.shape.rowLen (T.box (Fin.last m)).1 :=
    fun hlt => hb.1 (mem_iff_lt_rowLen.2 hlt)
  have h2 : (T.box (Fin.last m)).2 ≤ T.trunc.shape.rowLen (T.box (Fin.last m)).1 := by
    rcases hb.2.2 with h0 | hm
    · omega
    · have := mem_iff_lt_rowLen.1 hm
      omega
  have h3 : T.trunc.shape.rowLen (T.box (Fin.last m)).1 = (T.box (Fin.last m)).2 := by omega
  rw [HeckeAlgebraB.ContentRep.mem_addContents]
  refine ⟨(T.box (Fin.last m)).1, T.fst_box_lt h _, ?_, ?_⟩
  · rcases hb.2.1 with h0 | hm
    · exact Or.inl h0
    · have := mem_iff_lt_rowLen.1 hm
      exact Or.inr (by omega)
  · rw [h3]
    rfl

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram Polynomial

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- The value of a polynomial at a diagonal matrix is the diagonal matrix of its values at the
entries. -/
theorem aeval_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → R) (p : R[X]) :
    aeval (Matrix.diagonal d) p = Matrix.diagonal fun i => p.eval (d i) := by
  have h := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom R) d p
  rw [Matrix.diagonalAlgHom_apply, Matrix.diagonalAlgHom_apply] at h
  rw [h]
  congr 1
  funext i
  have h2 := Polynomial.aeval_algHom_apply (Pi.evalAlgHom R (fun _ : ι => R) i) d p
  rw [Pi.evalAlgHom_apply, Pi.evalAlgHom_apply] at h2
  rw [← h2, Polynomial.coe_aeval_eq_eval]

/-- The seminormal matrix of a Lagrange factor is diagonal: its entry at a tableau is the value
of the Lagrange polynomial at the quantum integer of the content of the last cell. -/
theorem seminormalRep_lagElt (ht : Admissible t) (n : ℕ) (μ : YoungDiagram) (c : ℤ) (m : ℕ) :
    seminormalRep ht (m + 1) (lagElt t n μ c m) = Matrix.diagonal fun V : Std (m + 1) =>
      (lagPoly t n μ c).eval (qnum t (V.content (Fin.last m))) := by
  have hjm := seminormalRep_jm ht (Fin.last m)
  rw [Fin.val_last] at hjm
  rw [lagElt, ← Polynomial.aeval_algHom_apply, hjm, aeval_diagonal]

/-- The seminormal matrix of a path element is diagonal. -/
theorem seminormalRep_stdElt_apply_of_ne (ht : Admissible t) (n : ℕ) :
    ∀ (m : ℕ) (S V W : Std m), V ≠ W → seminormalRep ht m (stdElt t n m S) V W = 0
  | 0, _, V, W, h => absurd (Subsingleton.elim V W) h
  | m + 1, S, V, W, h => by
    rw [stdElt_succ, map_mul, seminormalRep_lagElt, Matrix.mul_diagonal, seminormalRep_incl]
    split_ifs with hl
    · rw [seminormalRep_stdElt_apply_of_ne ht n m S.trunc V.trunc W.trunc
        fun e => h (Std.ext_trunc_last e hl), zero_mul]
    · rw [zero_mul]

/-- **The path elements are the diagonal matrix units on the shapes with at most `n` rows.**
For an admissible parameter, the diagonal entry of the seminormal matrix of the path element of
a standard tableau `S` at a tableau `V` with at most `n` rows is `1` if `V = S` and `0`
otherwise. -/
theorem seminormalRep_stdElt_apply_self (ht : Admissible t) (n : ℕ) :
    ∀ (m : ℕ) (S V : Std m), V.shape.colLen 0 ≤ n →
      seminormalRep ht m (stdElt t n m S) V V = if V = S then 1 else 0
  | 0, S, V, _ => by
    rw [stdElt_zero, map_one, Matrix.one_apply_eq, if_pos (Subsingleton.elim V S)]
  | m + 1, S, V, hV => by
    rw [stdElt_succ, map_mul, seminormalRep_lagElt, Matrix.mul_diagonal, seminormalRep_incl,
      if_pos rfl, seminormalRep_stdElt_apply_self ht n m S.trunc V.trunc
        (V.colLen_shape_trunc_le_of_le hV)]
    by_cases htr : V.trunc = S.trunc
    · rw [if_pos htr, one_mul]
      by_cases hc : V.content (Fin.last m) = S.content (Fin.last m)
      · rw [if_pos (Std.ext_trunc_content htr hc), hc]
        exact eval_lagPoly_self t n _ _ fun _ hc' =>
          ht.isUnit_qnum_sub (Finset.ne_of_mem_erase hc').symm
      · have hVS : V ≠ S := fun e => hc (by rw [e])
        rw [if_neg hVS]
        exact eval_lagPoly_of_mem t n _ _ (Finset.mem_erase.2
          ⟨hc, htr ▸ V.content_last_mem_addContents_of_le hV⟩)
    · have hVS : V ≠ S := fun e => htr (by rw [e])
      rw [if_neg htr, if_neg hVS, zero_mul]

end ContentRep

end HeckeAlgebraB
