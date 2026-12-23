import Canon.Published2.HumphriesHomology
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinWord
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.WordMatrix

/-!
# The quadratic function of a Seifert form and the twists of a word

The proofs about the Birman–Craggs homomorphisms use a Seifert form of the surface as a matrix. Its
quadratic function is the quadratic form of the matrix modulo two, and the matrix of a letter is the
action of a Dehn twist on homology.

## Main results

* `Published2.Links.BirmanCraggs.qval_eq_toQuadraticForm'`: the quadratic function.
* `Published2.Links.BirmanCraggs.letterMatrix_mulVec`: the matrix of a letter.
-/

open Matrix StableMappingClass.BirmanCraggs

noncomputable section

namespace Published2.Links.BirmanCraggs

/-- The quadratic function modulo two of a Seifert form is the quadratic form of its matrix with
entries modulo two. -/
theorem qval_eq_toQuadraticForm' {g : ℕ} (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (v : Fin g ⊕ Fin g → ℤ) : qval S v =
      (S.map (Int.castRingHom (ZMod 2))).toQuadraticForm' fun i => (v i : ZMod 2) := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  simp [qval, dotProduct, mulVec]

variable {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℤ)

/-- The skew part of a pairing is alternating. -/
theorem isAlt_sub_transpose : (Matrix.toBilin' (S - Sᵀ)).IsAlt := fun x => by
  rw [Matrix.toBilin'_apply', sub_mulVec, dotProduct_sub, mulVec_transpose, dotProduct_mulVec,
    dotProduct_comm, sub_self]

/-- **The matrix of a letter is the action of a Dehn twist on homology**, for every pairing `S` and
every letter. The curve of the twist has the class of the letter, the intersection form is the skew
part of `S`, and the letter with the sign `-1` is the inverse twist. -/
theorem letterMatrix_mulVec {n : ℕ} (C : Matrix m (Fin n) ℤ) (ε : Fin n → ℤˣ) (i : Fin n)
    (x : m → ℤ) : letterMatrix S C ε i *ᵥ x =
      (HumphriesHomology.twist (isAlt_sub_transpose S) (fun a => C a i) ^ (ε i : ℤ)) x := by
  set c : m → ℤ := fun a => C a i
  have hω : Matrix.toBilin' (S - Sᵀ) x c = -(c ᵥ* (S - Sᵀ) ⬝ᵥ x) := by
    rw [← (isAlt_sub_transpose S).neg_eq c x, Matrix.toBilin'_apply', dotProduct_mulVec]
  have hl : letterMatrix S C ε i *ᵥ x = x + Matrix.toBilin' (S - Sᵀ) x c • (ε i : ℤ) • c := by
    rw [letterMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hω]
    ext a
    simp [c]
    ring
  rw [hl]
  rcases Int.units_eq_one_or (ε i) with h | h
  · rw [h, Units.val_one, zpow_one, one_smul]
    rfl
  · rw [h, Units.val_neg, Units.val_one, _root_.zpow_neg_one, neg_one_smul]
    have hc : (Matrix.toBilin' (S - Sᵀ)).flip c c = 0 := isAlt_sub_transpose S c
    have hc' : (Matrix.toBilin' (S - Sᵀ)).flip c (-c) = 0 := by rw [map_neg, hc, neg_zero]
    exact (DFunLike.congr_fun (LinearEquiv.transvection.inv_eq hc hc') x).symm

end Published2.Links.BirmanCraggs

end
