/-
The product of a diagonal matrix unit of the first strands and the sign idempotent of the last
strands, in the seminormal matrices.
-/
import Canon.Lemmas.Hecke.Seminormal.SkewCorner
import Canon.Lemmas.Young.AddColumn
import Canon.Lemmas.Algebra.IdempotentTrace

/-!
# A matrix unit of the first strands times the sign idempotent of the last strands

Let `T` be a standard tableau with `m` cells and let `ε` be an idempotent of the Hecke algebra
on `n` strands on which every generator acts by `-1` from the left, such as the sign
idempotent. The product `p` of the diagonal matrix unit of `T`, in the Hecke algebra on the
first `m` strands, and of `ε`, in the Hecke algebra on the last `n` strands, is an idempotent of
the Hecke algebra on `m + n` strands. In its seminormal matrix:

* `HeckeAlgebraB.ContentRep.seminormalRep_incl_matUnit_mul_shift`: the entries are those of the
  matrix of `ε` between tableaux whose first `m` cells form `T`, and zero elsewhere;
* `HeckeAlgebraB.ContentRep.eq_addColumn_of_seminormalRep_incl_matUnit_mul_shift_ne_zero`: a
  non-zero entry in the row of a tableau whose shape has at most `n` rows forces this shape to
  be the shape of `T` with one cell added in each of the rows `0, …, n - 1`;
-/

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ} {m n : ℕ} (ht : Admissible t)

/-- **The entries.** The seminormal matrix of the product of the diagonal matrix unit of a
standard tableau `T` of the first `m` strands and of an element `z` of the Hecke algebra on the
last `n` strands: between two tableaux whose first `m` cells form `T` it is the matrix of `z`,
and it vanishes elsewhere. -/
theorem seminormalRep_incl_matUnit_mul_shift (T : Std m)
    (z : HeckeAlgebraB R ((t : R) - 1) t n) (U V : Std (m + n)) :
    seminormalRep ht (m + n)
        (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) (matUnit ht T T) *
          shift ((t : R) - 1) (t : R) m z) U V =
      if U.take n = T ∧ V.take n = T then
        seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m z) U V
      else 0 := by
  classical
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single U]
  · rw [seminormalRep_incl_add, if_pos rfl, seminormalRep_matUnit ht rfl, Matrix.single_apply]
    by_cases hU : U.take n = T
    · by_cases hV : V.take n = T
      · rw [if_pos ⟨hU.symm, hU.symm⟩, one_mul, if_pos ⟨hU, hV⟩]
      · rw [if_pos ⟨hU.symm, hU.symm⟩, one_mul, if_neg (fun h => hV h.2),
          seminormalRep_shift_apply_of_take_ne ht z (fun h => hV (h ▸ hU))]
    · rw [if_neg (fun h => hU h.1.symm), zero_mul, if_neg (fun h => hU h.1)]
  · intro W _ hW
    rw [seminormalRep_incl_add, seminormalRep_matUnit ht rfl, Matrix.single_apply]
    by_cases h1 : U.tailBox m = W.tailBox m
    · rw [if_pos h1]
      by_cases h2 : T = U.take n ∧ T = W.take n
      · exact absurd (Std.ext_take_tailBox (h2.2.symm.trans h2.1) h1.symm) hW
      · rw [if_neg h2, zero_mul]
    · rw [if_neg h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

section Sign

variable {ε : HeckeAlgebraB R ((t : R) - 1) t n}

/-- **The support.** Let every generator act by `-1` on `ε` from the left. If the seminormal
matrix of the product of the diagonal matrix unit of `T` and of `ε` on the last strands has a
non-zero entry in the row of a tableau `U` whose shape has at most `n` rows, then the first `m`
cells of `U` form `T`, and the shape of `U` is the shape of `T` with one cell added in each of
the rows `0, …, n - 1`. -/
theorem eq_addColumn_of_seminormalRep_incl_matUnit_mul_shift_ne_zero
    (hε : ∀ i : Fin (n - 1), T ((t : R) - 1) (t : R) i * ε = -ε) (T : Std m)
    {U V : Std (m + n)}
    (h : seminormalRep ht (m + n)
      (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) (matUnit ht T T) *
        shift ((t : R) - 1) (t : R) m ε) U V ≠ 0) (hU : U.shape.colLen 0 ≤ n) :
    U.take n = T ∧ V.take n = T ∧ U.shape = addColumn n T.shape := by
  rw [seminormalRep_incl_matUnit_mul_shift] at h
  have hT : U.take n = T ∧ V.take n = T := by
    by_contra hne
    exact h (if_neg hne)
  rw [if_pos hT] at h
  refine ⟨hT.1, hT.2, ?_⟩
  rw [← hT.1]
  exact U.shape_eq_addColumn (tailBox_fst_injective_of_seminormalRep_shift_ne_zero ht hε h) hU

variable [DecidableEq YoungDiagram]

end Sign

variable [DecidableEq YoungDiagram]

end ContentRep

end HeckeAlgebraB
