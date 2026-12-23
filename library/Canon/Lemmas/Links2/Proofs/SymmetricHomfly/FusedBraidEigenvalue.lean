/-
The eigenvalues of the braiding on the square of a symmetric power.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.TorusTwoEigen
import Canon.Published2.FusedBraid

/-!
# Eigenvalues of the braiding on pairs of monomials

In the proofs about torus links the braiding acts on pairs of monomials of degree `n` in two
colours, and the number of boxes of the second colour, `M ≤ n`, numbers its eigenvalues.  They are
the official eigenvalues of the fused braid, in the reverse order.

## Main result

* `Published2.Links.SymmetricHomfly.twoEigen_eq_eigenvalue`.
-/

namespace Published2.Links.SymmetricHomfly

open Published2

/-- The eigenvalue with the number `M ≤ n` is the official eigenvalue of the fused braid on the
summand `n - M`, whose Young diagram has the rows `2 n - M` and `M`. -/
theorem twoEigen_eq_eigenvalue {K : Type*} [Field K] (v : Kˣ) {n M : ℕ} (hM : M ≤ n) :
    Homfly.SymColour.twoEigen v n M =
      (FusedBraid.eigenvalue v n ⟨n - M, by omega⟩ : K) := by
  rw [Homfly.SymColour.twoEigen, FusedBraid.eigenvalue, Units.val_mul]
  congr 1
  · rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hM
    simp only [Nat.add_sub_cancel_left, add_assoc, pow_add, ← two_mul, pow_mul]
    simp
  · congr 2
    push_cast [Nat.cast_sub hM]
    ring

end Published2.Links.SymmetricHomfly
