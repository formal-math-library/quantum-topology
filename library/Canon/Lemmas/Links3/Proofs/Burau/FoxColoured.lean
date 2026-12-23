import Canon.Lemmas.Burau.MultiFoxColoured
import Canon.Published3.Burau.Coloured

/-!
# Coloured Burau matrices, from blocks and from free derivatives

The proofs on multivariable Alexander polynomials use two coloured Burau matrices of a braid word:
`Burau.colBurau`, a product of the blocks `Burau.colBlock`, and `Burau.foxMatrix`, made of the free
derivatives of the Artin automorphism of the word, read in the group ring of a commutative group.
Both are the official matrix `Published3.colouredBurau`.

## Main results

* `Published3.Links.Burau.colBurau_eq`, `Published3.Links.Burau.colBlock_eq`: the product of blocks
  and the block of a letter.
* `Published3.Links.Burau.foxMatrix_eq`, `Published3.Links.Burau.exists_foxMatrix_eq`: the matrix of
  free derivatives, and which official matrices are of this kind.
-/

namespace Published3.Links.Burau

open _root_.Burau

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The product of blocks** is the official coloured Burau matrix. -/
theorem colBurau_eq (w : List (Fin (n - 1) × Bool)) (c : Fin n → Rˣ) :
    colBurau w c = colouredBurau c w := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [colBurau_cons, ih]
    cases b <;> rfl

/-- **The block of a letter** is the official coloured Burau matrix of this letter on two
strands. -/
theorem colBlock_eq (b : Bool) (x y : Rˣ) :
    colBlock b x y = colouredBurau (![x, y] : Fin 2 → Rˣ) [((0 : Fin 1), b)] := by
  rw [← colBurau_eq, colBurau_cons, colBurau_nil, Matrix.mul_one]
  ext k l
  fin_cases k <;> fin_cases l <;> rfl

variable {A : Type*} [AddCommGroup A]

/-- **The matrix of free derivatives** of the Artin automorphism of a braid word `w`, read in the
group ring of `A` along `χ`, is the official coloured Burau matrix of `w`. The strand that starts in
the position `k` has the colour `χ (w x_k)`. -/
theorem foxMatrix_eq (w : List (Fin (n - 1) × Bool)) (χ : FreeGroup (Fin n) →* Multiplicative A) :
    foxMatrix w χ =
      colouredBurau (fun k => monomialUnit (χ (Braid.artinWordEquiv w (FreeGroup.of k)))) w := by
  rw [foxMatrix_eq_colBurau, colBurau_eq]

/-- Every official coloured Burau matrix whose colours are elements of a commutative group `A`, in
its group ring, is a matrix of free derivatives. -/
theorem exists_foxMatrix_eq (w : List (Fin (n - 1) × Bool)) (c : Fin n → Multiplicative A) :
    ∃ χ : FreeGroup (Fin n) →* Multiplicative A,
      foxMatrix w χ = colouredBurau (fun k => monomialUnit (c k)) w := by
  refine ⟨(FreeGroup.lift c).comp (Braid.artinWordEquiv w).symm.toMonoidHom, ?_⟩
  rw [foxMatrix_eq]
  congr 2
  funext k
  simp

end Published3.Links.Burau
