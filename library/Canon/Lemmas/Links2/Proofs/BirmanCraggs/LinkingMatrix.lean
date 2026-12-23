import Canon.Lemmas.Links2.Proofs.IntegralForm.RokhlinValue
import Canon.Published2.TwistWord
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.WordMatrix

/-!
# The linking matrix of a word of twists

The proofs about the Birman–Craggs homomorphisms compute the linking matrix of a word of Dehn twists
from the matrices of a Seifert pairing and of the homology classes of the curves. It is the official
linking matrix of the word. An eighth of its signature, modulo two, is the Rokhlin value of the form
with this matrix, whenever the form has one.

## Main results

* `Published2.Links.BirmanCraggs.wordMatrix_eq`: the linking matrices agree.
* `Published2.Links.BirmanCraggs.linkingMatrix_eq`: the same for a pairing on any group with a
  basis.
* `Published2.Links.BirmanCraggs.isRokhlinValue_iff`: the residue is the Rokhlin value.
-/

open Matrix StableMappingClass.BirmanCraggs

noncomputable section

namespace Published2.Links.BirmanCraggs

variable {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}

/-- **Linking matrices of words of twists.** For every Seifert pairing `S` on a group `ℤᵐ`, given by
its matrix, every family of classes, the columns of `C`, and all signs `ε`, the linking matrix of
the proofs is the official linking matrix of the word. -/
theorem wordMatrix_eq (S : Matrix m m ℤ) (C : Matrix m (Fin n) ℤ) (ε : Fin n → ℤˣ) :
    wordMatrix S C ε =
      TwistWord.linkingMatrix (Matrix.toBilin' S) fun i => (fun a => C a i, ε i) := by
  have h : ∀ i j, (Cᵀ * S * C) i j = Matrix.toBilin' S (fun a => C a i) fun a => C a j := by
    intro i j
    rw [Matrix.toBilin'_apply', Matrix.mul_assoc]
    simp [Matrix.mul_apply, dotProduct, mulVec]
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [wordMatrix, TwistWord.linkingMatrix, h, hij, hij.le, hij.ne]
  · simp [wordMatrix, TwistWord.linkingMatrix, h]
  · simp [wordMatrix, TwistWord.linkingMatrix, h, hij, hij.le, hij.ne', hij.not_gt]

/-- For a Seifert pairing on any free abelian group of finite rank, the official linking matrix of a
word of twists is the linking matrix of the proofs, for the matrices in a basis of the group. -/
theorem linkingMatrix_eq {A : Type*} [AddCommGroup A] (b : Module.Basis m ℤ A)
    (V : LinearMap.BilinForm ℤ A) (w : Fin n → A × ℤˣ) :
    TwistWord.linkingMatrix V w =
      wordMatrix (LinearMap.BilinForm.toMatrix b V) (Matrix.of fun a i => b.repr (w i).1 a)
        fun i => (w i).2 := by
  rw [wordMatrix_eq]
  have h : ∀ x y : A, V x y =
      Matrix.toBilin' (LinearMap.BilinForm.toMatrix b V) (b.repr x) (b.repr y) := by
    intro x y
    rw [Matrix.toBilin'_apply, ← Matrix.toBilin_apply b, Matrix.toBilin_toMatrix]
  ext i j
  simp only [TwistWord.linkingMatrix, Matrix.of_apply, h]

omit [DecidableEq m] in
/-- **The residue of a word is its Rokhlin value.** The form with the linking matrix of a word of
twists has a Rokhlin value exactly if the entries on the diagonal are even and the determinant is a
unit, and then the value is the residue of the proofs, an eighth of the signature modulo two. -/
theorem isRokhlinValue_iff (S : Matrix m m ℤ) (C : Matrix m (Fin n) ℤ) (ε : Fin n → ℤˣ)
    (μ : ZMod 2) :
    IntegralForm.IsRokhlinValue (Matrix.toBilin' (wordMatrix S C ε)) μ ↔
      (∀ i, Even (wordMatrix S C ε i i)) ∧ IsUnit (wordMatrix S C ε).det ∧
        μ = wordResidue S C ε := by
  rw [← IntegralForm.hasRokhlinValue_iff]
  constructor
  · rintro ⟨⟨-, h⟩, ⟨-, hu⟩, k, hk, rfl⟩
    exact ⟨h, hu, by rw [wordResidue, hk, Int.mul_ediv_cancel_left _ (by norm_num)]⟩
  · rintro ⟨h, hu, rfl⟩
    have he : Canon.IntegralForm.IsEven (wordMatrix S C ε) := ⟨isSymm_wordMatrix S C ε, h⟩
    exact ⟨he, ⟨isSymm_wordMatrix S C ε, hu⟩, _,
      (Int.mul_ediv_cancel' (Canon.IntegralForm.eight_dvd_signature he hu)).symm, rfl⟩

end Published2.Links.BirmanCraggs
