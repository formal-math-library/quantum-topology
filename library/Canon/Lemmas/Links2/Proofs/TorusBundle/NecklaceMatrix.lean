/-
The linking matrix of a necklace with alternating clasps is the official one.
-/
import Canon.Lemmas.TorusBundle.Exponent
import Canon.Published2.NecklaceMatrix

/-!
# The linking matrix of a necklace

The proofs take necklaces whose clasps alternate in sign, beginning with a given sign.  Their
linking matrix is the official linking matrix of a necklace for these signs.

## Main result

* `Published2.Links.TorusBundle.necklaceLinking_eq`
-/

namespace Published2.Links.TorusBundle

/-- **Linking matrices of necklaces agree.**  For all framings `a` and both signs `ε = ±1` the
matrix `Canon.necklaceLinking` is the official linking matrix of the necklace whose clasp between
the `i`-th component and the next one has the sign `(-1) ^ i * ε`. -/
theorem necklaceLinking_eq {n : ℕ} (a : Fin (n + 1) → ℤ) (ε : ℤˣ) :
    Canon.necklaceLinking a ε =
      Published2.NecklaceMatrix.linkingMatrix a fun i => (-1) ^ (i : ℕ) * ε := by
  have h (i j : Fin (n + 1)) : ((i : ℕ) + 1) % (n + 1) = j ↔ finRotate (n + 1) i = j := by
    rw [Fin.ext_iff, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  ext i j
  simp [Canon.necklaceLinking, Canon.necklaceEdge, Published2.NecklaceMatrix.linkingMatrix, h]

end Published2.Links.TorusBundle
