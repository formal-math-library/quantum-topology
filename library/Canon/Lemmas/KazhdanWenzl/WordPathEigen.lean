/-
The path idempotents of regular tableaux on words: orthogonality and Jucys–Murphy eigenvalues.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveRegular
import Canon.Lemmas.KazhdanWenzl.WordPathContinuity
import Canon.Lemmas.KazhdanWenzl.WordPathGeneric

/-!
# The path idempotents of regular tableaux on words

Let `q` be a unit of `ℂ`, for instance a root of unity, and let `S` be a standard tableau that is
regular at `q ^ 2` (`HeckeAlgebraB.ContentRep.IsRegular`). At the admissible parameters the
element of `S` acts on the words in `n` letters as the diagonal matrix unit of `S`, on which the
`j`-th Jucys–Murphy element has the eigenvalue `[c_S(j)]`, the quantum integer of the content of
the `j`-th cell of `S`. Both sides are continuous in the parameter, so the same holds at `q`:

* `QuantumGroup.OqSL.pathIdem_comp_self`, `pathIdem_comp_of_ne`: the path idempotents of the
  regular tableaux are idempotent and pairwise orthogonal.
* `QuantumGroup.OqSL.pathJm_mul_pathElt_heckeEnd`, `pathElt_mul_pathJm_heckeEnd`: on words, the
  `j`-th Jucys–Murphy element times the element of `S`, in either order, is `[c_S(j)]` times the
  path idempotent of `S`.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial CategoryTheory Filter Topology

namespace HeckeAlgebraB

namespace ContentRep

section Regular

variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}

/-- The last cell of a regular tableau lies in the first `n` rows. -/
theorem IsRegular.fst_box_last_lt {m : ℕ} {S : Std (m + 1)} (hS : IsRegular t n S) :
    (S.box (Fin.last m)).1 < n := by
  obtain ⟨x, hx, hxn, hxc⟩ := mem_addContents_iff_isAddable.1 hS.2.1
  rwa [← hx.eq_of_content_eq S.isAddable_box_last hxc]

/-- A regular tableau has at most `n` rows. -/
theorem IsRegular.colLen_le : ∀ {m : ℕ} {S : Std m}, IsRegular t n S → S.shape.colLen 0 ≤ n
  | 0, S, _ => by
    rw [Std.shape_eq_bot S]
    refine not_lt.1 fun h => ?_
    exact (YoungDiagram.notMem_bot _) (mem_iff_lt_colLen.2 h)
  | m + 1, S, hS => by
    refine not_lt.1 fun h => ?_
    have h1 : ((n, 0) : ℕ × ℕ) ∈ S.shape.cells := (mem_cells _).2 (mem_iff_lt_colLen.2 h)
    rw [S.cells_shape_eq_insert, Finset.mem_insert] at h1
    rcases h1 with h1 | h1
    · have h2 := hS.fst_box_last_lt
      rw [← h1] at h2
      exact lt_irrefl _ h2
    · exact absurd (mem_iff_lt_colLen.1 ((mem_cells _).1 h1)) (not_lt.2 hS.1.colLen_le)

end Regular

section MatUnit

variable {R : Type*} [CommRing R] {t : Rˣ} {m : ℕ}

/-- A Jucys–Murphy element multiplies the diagonal matrix unit of a standard tableau from the
left by the quantum integer of the content of the corresponding cell. -/
theorem jm_mul_matUnit (ht : Admissible t) (T : Std m) (j : Fin m) :
    jm t m j.val * matUnit ht T T = qnum t (T.content j) • matUnit ht T T := by
  classical
  apply seminormalRep_injective ht m
  rw [map_mul, map_smul, seminormalRep_matUnit ht rfl, seminormalRep_jm]
  ext U V
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with h
  · rw [h.1]
  · rw [mul_zero, mul_zero]

end MatUnit

end ContentRep

end HeckeAlgebraB

namespace QuantumGroup

namespace OqSL

variable (q : ℂˣ) (n : ℕ) {m : ℕ}

/-- The element of a regular tableau acts on words as an idempotent. -/
theorem pathIdem_comp_self {S : Std m} (hS : IsRegular (q ^ 2) n S) :
    pathIdem q n m S ≫ pathIdem q n m S = pathIdem q n m S := by
  have hx : WordContinuousAt n (fun p : ℂˣ => pathElt p n m S * pathElt p n m S) q :=
    (wordContinuousAt_pathElt n q hS).mul (wordContinuousAt_pathElt n q hS)
  have h := hx.heckeEnd_eq (wordContinuousAt_pathElt n q hS) fun p hp => by
    rw [heckeEnd_eq_iff, map_mul, wordRep_pathElt_eq_matUnit p n hp S hS.colLen_le, ← map_mul]
    exact congrArg _ ((matUnit_mul_matUnit hp rfl rfl).trans (if_pos rfl))
  rw [map_mul] at h
  exact h

/-- The elements of different regular tableaux act on words as orthogonal idempotents. -/
theorem pathIdem_comp_of_ne {S S' : Std m} (hS : IsRegular (q ^ 2) n S)
    (hS' : IsRegular (q ^ 2) n S') (h : S ≠ S') :
    pathIdem q n m S ≫ pathIdem q n m S' = 0 := by
  have hx : WordContinuousAt n (fun p : ℂˣ => pathElt p n m S' * pathElt p n m S) q :=
    (wordContinuousAt_pathElt n q hS').mul (wordContinuousAt_pathElt n q hS)
  have h1 := hx.heckeEnd_eq (wordContinuousAt_zero n m q) fun p hp => by
    rw [heckeEnd_eq_iff, map_mul, wordRep_pathElt_eq_matUnit p n hp S hS.colLen_le,
      wordRep_pathElt_eq_matUnit p n hp S' hS'.colLen_le, ← map_mul]
    exact congrArg _ ((matUnit_mul_matUnit hp rfl rfl).trans (if_neg (Ne.symm h)))
  rw [map_mul, map_zero] at h1
  exact h1

/-- **Eigenvalues of the Jucys–Murphy elements.** On the words in `n` letters, the `j`-th
Jucys–Murphy element times the element of a regular tableau `S` is the quantum integer of the
content of the `j`-th cell of `S` times the path idempotent of `S`. -/
theorem pathJm_mul_pathElt_heckeEnd {S : Std m} (hS : IsRegular (q ^ 2) n S) {j : ℕ}
    (hj : j < m) :
    heckeEnd q n m (pathJm q m j * pathElt q n m S) =
      qnum (q ^ 2) (S.content ⟨j, hj⟩) • pathIdem q n m S := by
  have hx : WordContinuousAt n (fun p : ℂˣ => pathJm p m j * pathElt p n m S) q :=
    (wordContinuousAt_jm n m j q).mul (wordContinuousAt_pathElt n q hS)
  have hy : WordContinuousAt n
      (fun p : ℂˣ => qnum (p ^ 2) (S.content ⟨j, hj⟩) • pathElt p n m S) q :=
    (wordContinuousAt_pathElt n q hS).smul (continuous_qnum_sq _).continuousAt
  have h := hx.heckeEnd_eq hy fun p hp => by
    rw [heckeEnd_eq_iff, map_mul, map_smul, wordRep_pathElt_eq_matUnit p n hp S hS.colLen_le,
      ← map_mul, ← map_smul]
    exact congrArg _ (jm_mul_matUnit hp S ⟨j, hj⟩)
  rw [h, map_smul]
  rfl

/-- On the words in `n` letters, the element of a regular tableau `S` times the `j`-th
Jucys–Murphy element is the quantum integer of the content of the `j`-th cell of `S` times the
path idempotent of `S`. -/
theorem pathElt_mul_pathJm_heckeEnd {S : Std m} (hS : IsRegular (q ^ 2) n S) {j : ℕ}
    (hj : j < m) :
    heckeEnd q n m (pathElt q n m S * pathJm q m j) =
      qnum (q ^ 2) (S.content ⟨j, hj⟩) • pathIdem q n m S := by
  have hx : WordContinuousAt n (fun p : ℂˣ => pathElt p n m S * pathJm p m j) q :=
    (wordContinuousAt_pathElt n q hS).mul (wordContinuousAt_jm n m j q)
  have hy : WordContinuousAt n
      (fun p : ℂˣ => qnum (p ^ 2) (S.content ⟨j, hj⟩) • pathElt p n m S) q :=
    (wordContinuousAt_pathElt n q hS).smul (continuous_qnum_sq _).continuousAt
  have h := hx.heckeEnd_eq hy fun p hp => by
    rw [heckeEnd_eq_iff, map_mul, map_smul, wordRep_pathElt_eq_matUnit p n hp S hS.colLen_le,
      ← map_mul, ← map_smul]
    have e := matUnit_mul_aeval_jm hp S ⟨j, hj⟩ X
    rw [aeval_X, eval_X] at e
    exact congrArg _ e
  rw [h, map_smul]
  rfl

end OqSL

end QuantumGroup
