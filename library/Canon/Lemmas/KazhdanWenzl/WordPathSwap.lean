import Canon.Lemmas.Hecke.Seminormal.PathEigen
import Canon.Lemmas.KazhdanWenzl.WordPathEigen

/-!
# The swap of two path idempotents on words

Let `S` be a standard tableau that is regular at `q ^ 2` and whose entries `i + 1`, `i + 2` can
be exchanged to a regular tableau `S'`. If the Jucys–Murphy elements act on the image of the
element of `S` on the comodule of words by the quantum integers of the contents of `S`, and the
element of `S` acts as an idempotent `p`, then the generator `T_i` carries the image of `p` to
that of the idempotent `p'` of `S'` and back:
`p T_i p' T_i p = (t [d - 1] [d + 1] / [d] ^ 2) p`, with `t = q ^ 2` and `d` the axial distance
of the two entries. The proof is the algebraic one of
`HeckeAlgebraB.ContentRep.map_stdElt_swap`: `T_i p - α p` is a joint eigenvector of the
Jucys–Murphy elements with the contents of `S'`.

* `QuantumGroup.OqSL.pathIdem_swap_of_eigen`: the swap identity from the eigenvalues and the
  idempotency, over any field.
* `QuantumGroup.OqSL.pathIdem_swap`: the swap identity over `ℂ` for regular tableaux, where the
  eigenvalues are known (`QuantumGroup.OqSL.pathJm_mul_pathElt_heckeEnd`); the idempotency
  follows from them, since the element of a regular tableau fixes the joint eigenvectors of its
  contents.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram CategoryTheory

namespace QuantumGroup

namespace OqSL

variable {k : Type*} [Field k] (q : kˣ) (n : ℕ) {m : ℕ}

/-- **The swap identity from the eigenvalues.** Let `S` be a regular tableau whose entries
`i + 1`, `i + 2` can be exchanged to a regular tableau, with axial distance `d`. If the
Jucys–Murphy elements act on the image of the element of `S` on words by the quantum integers
of the contents of `S`, and the element of `S` acts as an idempotent, then the generator `T_i`
carries the image of the one idempotent to that of the other and back, with the factor
`t [d - 1] [d + 1] / [d] ^ 2`. -/
theorem pathIdem_swap_of_eigen {S : Std m} (hS : IsRegular (q ^ 2) n S) (i : Fin m)
    (h : i.val + 1 < m) (hd : 2 ≤ |S.content ⟨i.val + 1, h⟩ - S.content i|)
    (hS' : IsRegular (q ^ 2) n (S.swap i h hd))
    (hE : ∀ (j : ℕ) (hj : j < m), heckeEnd q n m (pathJm q m j * pathElt q n m S) =
      qnum (q ^ 2) (S.content ⟨j, hj⟩) • pathIdem q n m S)
    (hI : pathIdem q n m S ≫ pathIdem q n m S = pathIdem q n m S) :
    pathIdem q n m S ≫ heckeEnd q n m (T _ _ ⟨i.val, by omega⟩) ≫
        pathIdem q n m (S.swap i h hd) ≫ heckeEnd q n m (T _ _ ⟨i.val, by omega⟩) ≫
        pathIdem q n m S =
      ((q : k) ^ 2 * qnum (q ^ 2) (S.content ⟨i.val + 1, h⟩ - S.content i - 1) *
          qnum (q ^ 2) (S.content ⟨i.val + 1, h⟩ - S.content i + 1) /
          qnum (q ^ 2) (S.content ⟨i.val + 1, h⟩ - S.content i) ^ 2) •
        pathIdem q n m S := by
  obtain ⟨i, hi⟩ := i
  let φ : HeckeAlgebraB k (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) m →ₐ[k]
      End (wordComodule q n m) := heckeEnd q n m
  have hu := isUnit_qnum_sub_of_swap (q ^ 2) n m S i h hd hS hS'
  rw [qnum_sub_qnum] at hu
  have hd0 : qnum (q ^ 2) (S.content ⟨i + 1, h⟩ - S.content ⟨i, hi⟩) ≠ 0 := by
    intro h0
    have h1 := qnum_neg (q ^ 2) (S.content ⟨i + 1, h⟩ - S.content ⟨i, hi⟩)
    rw [neg_sub, h0, mul_zero, neg_zero] at h1
    rw [h1, mul_zero] at hu
    exact not_isUnit_zero hu
  have hα : zp (q ^ 2) (S.content ⟨i + 1, h⟩ - S.content ⟨i, hi⟩) /
      qnum (q ^ 2) (S.content ⟨i + 1, h⟩ - S.content ⟨i, hi⟩) *
        (qnum (q ^ 2) (S.content ⟨i + 1, h⟩) - qnum (q ^ 2) (S.content ⟨i, hi⟩)) =
      1 + (((q ^ 2 : kˣ) : k) - 1) * qnum (q ^ 2) (S.content ⟨i + 1, h⟩) := by
    have h1 := zp_add (q ^ 2) (S.content ⟨i + 1, h⟩ - S.content ⟨i, hi⟩) (S.content ⟨i, hi⟩)
    rw [sub_add_cancel] at h1
    rw [sub_one_mul_qnum, qnum_sub_qnum, h1]
    field_simp
    ring
  have key := map_stdElt_swap (q ^ 2) n S i h hd hS hS' φ
    (fun j hj => by rw [← map_mul]; exact hE j hj) hI _ hα
  rw [swap_factor_eq (q ^ 2) hd0] at key
  simp only [End.mul_def] at key
  exact key

section Complex

variable (q : ℂˣ) (n : ℕ) {m : ℕ}

/-- **Swap.** For a regular tableau `S` whose entries `i + 1`, `i + 2` can be exchanged to a
regular tableau, with axial distance `d`, the generator `T_i` carries the image of the one
idempotent to that of the other and back, with the factor `t [d - 1] [d + 1] / [d] ^ 2`. -/
theorem pathIdem_swap {S : Std m} (hS : IsRegular (q ^ 2) n S) (i : Fin m)
    (h : i.val + 1 < m) (hd : 2 ≤ |S.content ⟨i.val + 1, h⟩ - S.content i|)
    (hS' : IsRegular (q ^ 2) n (S.swap i h hd)) :
    pathIdem q n m S ≫ heckeEnd q n m (T _ _ ⟨i.val, by omega⟩) ≫
        pathIdem q n m (S.swap i h hd) ≫ heckeEnd q n m (T _ _ ⟨i.val, by omega⟩) ≫
        pathIdem q n m S =
      ((q : ℂ) ^ 2 * qnum (q ^ 2) (S.content ⟨i.val + 1, h⟩ - S.content i - 1) *
          qnum (q ^ 2) (S.content ⟨i.val + 1, h⟩ - S.content i + 1) /
          qnum (q ^ 2) (S.content ⟨i.val + 1, h⟩ - S.content i) ^ 2) •
        pathIdem q n m S := by
  have hE : ∀ (j : ℕ) (hj : j < m), heckeEnd q n m (pathJm q m j * pathElt q n m S) =
      qnum (q ^ 2) (S.content ⟨j, hj⟩) • pathIdem q n m S :=
    fun j hj => pathJm_mul_pathElt_heckeEnd q n hS hj
  refine pathIdem_swap_of_eigen q n hS i h hd hS' hE ?_
  let φ : HeckeAlgebraB ℂ (((q ^ 2 : ℂˣ) : ℂ) - 1) ((q ^ 2 : ℂˣ) : ℂ) m →ₐ[ℂ]
      End (wordComodule q n m) := heckeEnd q n m
  exact map_stdElt_mul_of_eigen (q ^ 2) n m S hS φ (pathIdem q n m S)
    fun j hj => by rw [← hE j hj]; exact (map_mul φ _ _).symm

end Complex

end OqSL

end QuantumGroup
