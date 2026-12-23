/-
Signature of diagonal matrices and of matrices of size one.
-/
import Canon.Lemmas.Inertia.Basic

/-!
# Signature of diagonal matrices and of matrices of size one

* `Matrix.signature_diagonal`: the signature of a real diagonal matrix is the sum of the signs of
  its diagonal entries.
* `Matrix.signature_of_subsingleton`: a real matrix of size one has the sign of its entry as
  signature.
* `Matrix.signature_map_intCast_of_subsingleton`: the same for an integer matrix of size one, as
  for the linking matrix of a framed knot.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The signature of a real diagonal matrix is the sum of the signs of its diagonal entries. -/
theorem signature_diagonal (d : n → ℝ) :
    (diagonal d).signature = ∑ i, (SignType.sign (d i) : ℤ) := by
  unfold signature
  rw [posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype,
    Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (d i) 0 with h | h | h
  · simp [h, h.not_gt, sign_neg h]
  · simp [h]
  · simp [h, h.not_gt, sign_pos h]

/-- A real matrix of size one has the sign of its entry as signature. -/
theorem signature_of_subsingleton [Subsingleton n] (B : Matrix n n ℝ) (i : n) :
    B.signature = (SignType.sign (B i i) : ℤ) := by
  have hB : B = diagonal fun j => B j j := by
    ext a b
    rw [Subsingleton.elim b a, diagonal_apply_eq]
  have hu : (Finset.univ : Finset n) = {i} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i, fun j _ => Subsingleton.elim j i⟩
  rw [hB, signature_diagonal, hu, Finset.sum_singleton, diagonal_apply_eq]

/-- An integer matrix of size one, read as a real matrix, has the sign of its entry as
signature. -/
theorem signature_map_intCast_of_subsingleton [Subsingleton n] (B : Matrix n n ℤ) (i : n) :
    (B.map (Int.cast : ℤ → ℝ)).signature = Int.sign (B i i) := by
  rw [signature_of_subsingleton _ i, map_apply]
  rcases lt_trichotomy (B i i) 0 with h | h | h
  · have h' : ((B i i : ℤ) : ℝ) < 0 := by exact_mod_cast h
    rw [sign_neg h', Int.sign_eq_neg_one_of_neg h]
    rfl
  · rw [h]
    simp
  · have h' : (0 : ℝ) < ((B i i : ℤ) : ℝ) := by exact_mod_cast h
    rw [sign_pos h', Int.sign_eq_one_of_pos h]
    rfl

end Matrix
