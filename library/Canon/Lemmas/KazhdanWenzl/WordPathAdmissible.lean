/-
The path elements of the Hecke algebra acting on words, at admissible parameters.
-/
import Canon.Lemmas.Hecke.Seminormal.PathElementMatrix
import Canon.Lemmas.KazhdanWenzl.WordBlocks
import Canon.Lemmas.KazhdanWenzl.WordPathElement

/-!
# Path elements on words at admissible parameters

Let `q` be a unit of a field with `q ^ 2` admissible. On the comodule of the words of length `m`
in `n` letters the element `QuantumGroup.OqSL.pathElt q n m S` of a standard tableau `S` acts as
the diagonal matrix unit of `S` among the tableaux with at most `n` rows, since the kernel of
the action consists of the elements whose seminormal matrices vanish on these tableaux. This
file records two consequences, as identities between endomorphisms of the comodule of words:

* `QuantumGroup.OqSL.exists_heckeEnd_pathElt_mul_mul_of_admissible`: a compression by the
  element of a tableau is a scalar multiple of it;
* `QuantumGroup.OqSL.heckeEnd_pathElt_mul_T_of_right_of_admissible`: a generator at two
  consecutive entries in one row multiplies the element of the tableau by `q ^ 2`, on the
  right.

They are stated for every standard tableau; at a parameter that is not admissible they are
obtained for regular tableaux by continuity, in `Canon.Lemmas.KazhdanWenzl.WordPathIdempotent`.
-/

universe u

open CategoryTheory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep

variable {R : Type*} [CommRing R] {t : Rˣ} {m : ℕ}

/-- The seminormal matrix of a path element is the diagonal matrix of its diagonal entries. -/
theorem seminormalRep_stdElt_eq_diagonal (ht : Admissible t) (n m : ℕ) (S : Std m) :
    seminormalRep ht m (stdElt t n m S) =
      Matrix.diagonal fun V => seminormalRep ht m (stdElt t n m S) V V := by
  ext V W
  by_cases h : V = W
  · subst h
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, seminormalRep_stdElt_apply_of_ne ht n m S V W h]

/-- The row of the seminormal matrix of a generator at a tableau in which the second of the two
entries lies directly to the right of the first: `t` on the diagonal and `0` elsewhere. -/
theorem seminormalRep_T_apply_row_of_right (ht : Admissible t) (i : Fin (m - 1)) (U V : Std m)
    (h : U.box (posR i) = ((U.box (posL i)).1, (U.box (posL i)).2 + 1)) :
    seminormalRep ht m (T ((t : R) - 1) (t : R) i) U V = if V = U then (t : R) else 0 := by
  have hd : U.content (posR i) - U.content (posL i) = 1 := by
    simp only [Std.content, h]
    push_cast
    exact sub_eq_iff_eq_add'.2 (add_sub_right_comm _ _ _)
  rw [seminormalRep_T_apply]
  by_cases hVU : V = U
  · subst hVU
    rw [if_pos rfl, if_pos rfl, hd, diagC_one, offC_of_not_le t (by norm_num), ite_self, add_zero]
  · rw [if_neg hVU, if_neg hVU, zero_add]
    split_ifs with hc
    · have h1 := congrFun hc (posL i)
      have h2 := congrFun hc (posR i)
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
      have hdV : V.content (posR i) - V.content (posL i) = -1 := by
        rw [h1, h2]
        linarith
      rw [hdV, offC_of_not_le t (by norm_num)]
    · rfl

end ContentRep

end HeckeAlgebraB

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ) (ht : Admissible (q ^ 2)) {m : ℕ}

/-- Two elements of the Hecke algebra whose seminormal matrices agree on the rows of the tableaux
with at most `n` rows act in the same way on the comodule of the words in `n` letters. -/
theorem heckeEnd_eq_of_seminormalRep
    (x y : HeckeAlgebraB k (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) m)
    (h : ∀ U V : Std m, U.shape.colLen 0 ≤ n →
      seminormalRep ht m x U V = seminormalRep ht m y U V) :
    heckeEnd q n m x = heckeEnd q n m y := by
  rw [← sub_eq_zero, ← map_sub, heckeEnd_eq_zero_iff q n ht]
  intro U V hU
  rw [map_sub, Matrix.sub_apply, h U V hU, sub_self]

include ht in
/-- For an admissible parameter the compression of an element of the Hecke algebra by the
element of a standard tableau acts on words as a scalar multiple of the element of the tableau:
the scalar is the diagonal entry of the seminormal matrix at the tableau. -/
theorem exists_heckeEnd_pathElt_mul_mul_of_admissible (S : Std m)
    (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    ∃ c : k, heckeEnd q n m (pathElt q n m S * h * pathElt q n m S) =
      heckeEnd q n m (c • pathElt q n m S) := by
  have key : ∀ h : HeckeAlgebraB k (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) m,
      heckeEnd q n m (stdElt (q ^ 2) n m S * h * stdElt (q ^ 2) n m S) =
        heckeEnd q n m (seminormalRep ht m h S S • stdElt (q ^ 2) n m S) := by
    intro h
    refine heckeEnd_eq_of_seminormalRep q n ht _ _ fun U V hU => ?_
    rw [map_mul, map_mul, map_smul, seminormalRep_stdElt_eq_diagonal ht n m S,
      Matrix.mul_diagonal, Matrix.diagonal_mul, seminormalRep_stdElt_apply_self ht n m S U hU,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hUS : U = S
    · subst hUS
      rw [if_pos rfl, one_mul]
      by_cases hVU : V = U
      · subst hVU
        rw [Matrix.diagonal_apply_eq, seminormalRep_stdElt_apply_self ht n m V V hU, if_pos rfl]
      · rw [Matrix.diagonal_apply_ne _ (Ne.symm hVU), mul_zero]
        by_cases hsh : U.shape = V.shape
        · rw [seminormalRep_stdElt_apply_self ht n m U V (hsh ▸ hU), if_neg hVU, mul_zero]
        · rw [seminormalRep_apply_of_shape_ne ht h U V hsh, zero_mul]
    · rw [if_neg hUS, zero_mul, zero_mul]
      by_cases hUV : U = V
      · subst hUV
        rw [Matrix.diagonal_apply_eq, seminormalRep_stdElt_apply_self ht n m S U hU, if_neg hUS,
          mul_zero]
      · rw [Matrix.diagonal_apply_ne _ hUV, mul_zero]
  exact ⟨_, key h⟩

include ht in
/-- For an admissible parameter, a generator at two consecutive entries of a standard tableau
the second of which lies directly to the right of the first multiplies the element of the
tableau by `q ^ 2` on words, from the right. -/
theorem heckeEnd_pathElt_mul_T_of_right_of_admissible (S : Std m) (i : Fin (m - 1))
    (h : S.box (TensorRep.posR i) =
      ((S.box (TensorRep.posL i)).1, (S.box (TensorRep.posL i)).2 + 1)) :
    heckeEnd q n m (pathElt q n m S * T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i) =
      heckeEnd q n m ((q : k) ^ 2 • pathElt q n m S) := by
  have key : heckeEnd q n m
        (stdElt (q ^ 2) n m S * T (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) i) =
      heckeEnd q n m (((q ^ 2 : kˣ) : k) • stdElt (q ^ 2) n m S) := by
    refine heckeEnd_eq_of_seminormalRep q n ht _ _ fun U V hU => ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, map_mul,
      seminormalRep_stdElt_eq_diagonal ht n m S, Matrix.diagonal_mul,
      seminormalRep_stdElt_apply_self ht n m S U hU]
    by_cases hUS : U = S
    · subst hUS
      rw [if_pos rfl, one_mul, seminormalRep_T_apply_row_of_right ht i U V h]
      by_cases hVU : V = U
      · subst hVU
        rw [if_pos rfl, Matrix.diagonal_apply_eq,
          seminormalRep_stdElt_apply_self ht n m V V hU, if_pos rfl, mul_one]
      · rw [if_neg hVU, Matrix.diagonal_apply_ne _ (Ne.symm hVU), mul_zero]
    · rw [if_neg hUS, zero_mul]
      by_cases hUV : U = V
      · subst hUV
        rw [Matrix.diagonal_apply_eq, seminormalRep_stdElt_apply_self ht n m S U hU,
          if_neg hUS, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ hUV, mul_zero]
  exact key

end OqSL

end QuantumGroup
