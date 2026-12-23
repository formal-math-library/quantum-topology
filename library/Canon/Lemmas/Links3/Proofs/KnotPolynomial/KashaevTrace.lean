import Canon.Other.Proofs.KnotPolynomial.KashaevInvariant
import Canon.Published3.YangBaxter.CloseStrands

/-!
# Kashaev's braid operators with all strands but the first closed

Kashaev's invariant is read off the operator `Canon.Kashaev.openTrace` on the first strand of a
braid.  It is the official operator `Published3.YangBaxter.closeStrands` of the R-matrix
representation of the braid, with the matrix `μ` on every strand but the first.
-/

namespace Published3.Links

open Canon Canon.Kashaev YangBaxter

/-- **All strands but the first closed**: the operator on the first strand of a braid is the
official one, for Kashaev's representation of the braid and the matrix `μ` on each closed strand. -/
theorem openTrace_apply (N : ℕ) {n : ℕ} (w : BraidWord (n + 1)) (i j : Fin N) :
    openTrace N w i j = closeStrands (fun _ : Fin n => muMatrix N)
      ((braidMatrix N w).submatrix (· ∘ Fin.cast (n.add_comm 1)) (· ∘ Fin.cast (n.add_comm 1)))
        (fun _ : Fin 1 => i) fun _ => j := by
  simp only [openTrace, closeStrands, Matrix.of_apply, Matrix.submatrix_apply,
    Fin.append_left_eq_cons]
  rfl

end Published3.Links
