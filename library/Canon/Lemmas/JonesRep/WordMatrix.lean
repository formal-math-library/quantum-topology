import Canon.Lemmas.JonesRep.Rep

/-!
# The matrix of a braid word in the path model

A braid word on `n` strands is a list of letters `(i, b)`, the letter `(i, true)` standing for
the Artin generator `σ i` and `(i, false)` for its inverse. `JonesRep.wordMatrix r n ℓ w` is the
unitary matrix by which the braid of the word `w` acts on the sector of the path model spanned by
the walks of `n` steps from `1` to `ℓ`: the product, in the order of the word, of the braid
matrices of the generators and of their conjugate transposes for the inverses.
-/

namespace JonesRep

open Braid

variable {r n ℓ : ℕ}

/-- The matrix of a braid word in the sector of the walks from `1` to `ℓ` of the path model: the
value of the homomorphism `sectorHom` on the braid of the word. It is the product of the matrices
of the letters, the first letter giving the leftmost factor. -/
noncomputable def wordMatrix (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Path r n ℓ) (Path r n ℓ) ℂ :=
  (sectorHom r n ℓ (BraidGroup.mk n (FreeGroup.mk w)) : Matrix (Path r n ℓ) (Path r n ℓ) ℂ)

/-- The matrix of the empty word is the identity. -/
@[simp]
theorem wordMatrix_nil : wordMatrix r n ℓ [] = 1 := by
  unfold wordMatrix
  rw [← FreeGroup.one_eq_mk, map_one, map_one]
  rfl

/-- The matrix of a concatenation of words is the product of their matrices. -/
theorem wordMatrix_append (w w' : List (Fin (n - 1) × Bool)) :
    wordMatrix r n ℓ (w ++ w') = wordMatrix r n ℓ w * wordMatrix r n ℓ w' := by
  unfold wordMatrix
  rw [← FreeGroup.mul_mk, map_mul, map_mul]
  rfl

/-- The matrix of the one-letter word of a generator is its braid matrix. -/
theorem wordMatrix_singleton_true (i : Fin (n - 1)) :
    wordMatrix r n ℓ [(i, true)] = braidMatrix r n ℓ i := by
  unfold wordMatrix
  rw [← FreeGroup.of, BraidGroup.mk_of, sectorHom_σ]

/-- The matrix of the one-letter word of the inverse of a generator is the conjugate transpose
of its braid matrix. -/
theorem wordMatrix_singleton_false (i : Fin (n - 1)) :
    wordMatrix r n ℓ [(i, false)] = star (braidMatrix r n ℓ i) := by
  unfold wordMatrix
  have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
    rw [FreeGroup.of, FreeGroup.inv_mk]
    rfl
  rw [h, map_inv, map_inv, BraidGroup.mk_of, Matrix.UnitaryGroup.inv_val, sectorHom_σ]

/-- The matrix of a word that begins with a generator. -/
theorem wordMatrix_cons_true (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    wordMatrix r n ℓ ((i, true) :: w) = braidMatrix r n ℓ i * wordMatrix r n ℓ w := by
  rw [← List.singleton_append, wordMatrix_append, wordMatrix_singleton_true]

/-- The matrix of a word that begins with the inverse of a generator. -/
theorem wordMatrix_cons_false (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    wordMatrix r n ℓ ((i, false) :: w) = star (braidMatrix r n ℓ i) * wordMatrix r n ℓ w := by
  rw [← List.singleton_append, wordMatrix_append, wordMatrix_singleton_false]

/-- The matrix of a braid word is unitary. -/
theorem wordMatrix_mem_unitaryGroup (w : List (Fin (n - 1) × Bool)) :
    wordMatrix r n ℓ w ∈ Matrix.unitaryGroup (Path r n ℓ) ℂ :=
  (sectorHom r n ℓ (BraidGroup.mk n (FreeGroup.mk w))).2

/-- The matrix of the inverse word, the letters in reverse order with their flags changed, is the
conjugate transpose of the matrix of the word. -/
theorem wordMatrix_invRev (w : List (Fin (n - 1) × Bool)) :
    wordMatrix r n ℓ (FreeGroup.invRev w) = star (wordMatrix r n ℓ w) := by
  unfold wordMatrix
  rw [← FreeGroup.inv_mk, map_inv, map_inv, Matrix.UnitaryGroup.inv_val]

end JonesRep
