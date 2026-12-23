import Canon.Lemmas.Links3.Proofs.Burau.ColouredMatrix
import Canon.Other.Proofs.Lemmas.Braid.Burau.Minor
import Canon.Published3.Burau.ClosedBraid

/-!
# The Burau minor

Some proofs take the coloured Burau matrix in another basis, with rows for the lower ends of the
strands. For colours that are constant on the components of the closed braid, its minor is the
official one of the inverse word, for the inverse colours.
-/

open Braid.BraidGroup Matrix

namespace Published3.Links.BurauMinor

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The Burau minor.** Let the colours `T` of the strands be constant on the components of the
closed braid of the word `w`. The minor of the proofs is the official minor of the inverse word, for
the inverse colours. -/
theorem burauMinor_eq (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ)
    (hT : T ∘ toPerm (n + 1) (mk (n + 1) (FreeGroup.mk w)) = T) :
    Canon.BraidWord.burauMinor w T = burauMinor T⁻¹ (FreeGroup.invRev w) := by
  set B := colouredBurau T⁻¹ (FreeGroup.invRev w)
  have h : (1 - Canon.BraidWord.burauMatrix w T).submatrix Fin.castSucc Fin.castSucc =
      diagonal (fun p : Fin n => (T p.castSucc : R)) *
        (1 - B).submatrix Fin.castSucc Fin.castSucc *
          diagonal fun q => (((T q.castSucc)⁻¹ : Rˣ) : R) := by
    ext p q
    rw [burauMatrix_eq_colouredBurau w T T hT.symm]
    simp only [submatrix_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_sub, sub_mul,
      one_apply]
    split_ifs with hpq
    · simp [hpq, B]
    · simp [B]
  rw [Canon.BraidWord.burauMinor, h, det_mul, det_mul, det_diagonal, det_diagonal, mul_comm,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [burauMinor, B]

end Published3.Links.BurauMinor
