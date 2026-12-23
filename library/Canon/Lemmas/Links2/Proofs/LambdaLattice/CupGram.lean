import Canon.Lemmas.Subfactor.Chirality.CupGram
import Canon.Published2.AnnularTL.CupGram

/-!
# The Gram matrix of the cup insertions

The proofs number the cup insertions around an element that all caps kill from `1`.  Their Gram
matrix is the official one of the cups around a lowest weight vector of the annular Temperley–Lieb
tangles, whose rows and columns are numbered from `0`.

## Main result

* `Published2.Links.LambdaLattice.cupGram_eq`
-/

namespace Published2.Links.LambdaLattice

/-- For every λ-lattice, every positive depth and every phase the Gram matrix of the proofs is the
official one at the modulus of the lattice. -/
theorem cupGram_eq {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (n : ℕ+) (ω : ℂ) (i j : Fin (2 * n + 2)) :
    L.cupGram n ω (i + 1) (j + 1) = Published2.AnnularTL.cupGram n L.modulus ω i j := by
  have h (a b : ℕ) : (if a + 1 = b then 1 else if a = 2 * n + 1 ∧ b = 0 then ω else 0) =
      (if a + 1 = b then 1 else 0) + if a = 2 * n + 1 ∧ b = 0 then ω else 0 := by
    split_ifs <;> first | omega | simp
  simp only [_root_.LambdaLattice.cupGram, Published2.AnnularTL.cupGram, Matrix.add_apply,
    Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, h, star_add,
    apply_ite star, star_one, star_zero, add_left_inj, Fin.ext_iff, smul_eq_mul, Nat.add_eq_right]
  simp only [eq_comm (a := (j : ℕ)) (b := i), eq_comm (a := (j : ℕ)) (b := i + 1),
    and_comm (a := (i : ℕ) = 0), Complex.star_def]
  ring

end Published2.Links.LambdaLattice
