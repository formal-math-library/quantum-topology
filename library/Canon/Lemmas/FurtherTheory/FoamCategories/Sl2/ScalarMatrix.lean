/-
Values of the matrix `Q` of categorified quantum sl_m.
-/
import Canon.FoamCategories.Sl2.QuantumSl
import Canon.Lemmas.KLR.BraidCorrection

/-!
# Values of the matrix `Q`

The entries of the matrix `FoamCat.Sl2.slQ` and their divided differences, at neighbouring and at
distant nodes, and what becomes of them when the nodes are counted from the other end.

* `FurtherTheory.evalTwo_slQ_of_adjacent`, `FurtherTheory.divDiff_slQ_of_adjacent`: neighbours.
* `FurtherTheory.evalTwo_slQ_rev`, `FurtherTheory.divDiff_slQ_rev`: from the other end the entries
  are their values at the negatives.
-/

open FoamCat.Sl2

namespace FurtherTheory

variable {k : Type} [CommRing k] {m : ℕ} {A : Type*} [Ring A] [Algebra k A] {i j : Fin (m - 1)}

/-- An entry of `slQ` at joined nodes. -/
theorem evalTwo_slQ_of_adjacent (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) (x y : A) :
    KLRAlgebra.evalTwo (slQ k m i j) 1 x y =
      (slScalar k m i j).1 • x + (slScalar k m j i).1 • y := by
  have hij : i ≠ j := by
    rintro rfl
    omega
  rw [slQ, if_neg hij, if_pos h, KLRAlgebra.evalTwo_add, MvPolynomial.C_mul_X_eq_monomial,
    MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.evalTwo_monomial, KLRAlgebra.evalTwo_monomial]
  simp

/-- An entry of `slQ` at distant nodes. -/
theorem evalTwo_slQ_of_not_adjacent (hij : i ≠ j) (h : ¬((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1))
    (x y : A) : KLRAlgebra.evalTwo (slQ k m i j) 1 x y = (slScalar k m i j).1 • 1 := by
  rw [slQ, if_neg hij, if_neg h, ← MvPolynomial.monomial_zero', KLRAlgebra.evalTwo_monomial]
  simp

/-- The divided difference of an entry of `slQ` at joined nodes. -/
theorem divDiff_slQ_of_adjacent (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) (x y z : A) :
    KLRAlgebra.divDiff (slQ k m i j) 1 x y z = (slScalar k m i j).1 • 1 := by
  have hij : i ≠ j := by
    rintro rfl
    omega
  rw [slQ, if_neg hij, if_pos h, KLRAlgebra.divDiff_add, MvPolynomial.C_mul_X_eq_monomial,
    MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.divDiff_monomial, KLRAlgebra.divDiff_monomial]
  simp

/-- The divided difference of an entry of `slQ` vanishes at nodes that are not joined. -/
theorem divDiff_slQ_of_not_adjacent (h : ¬((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1)) (x y z : A) :
    KLRAlgebra.divDiff (slQ k m i j) 1 x y z = 0 := by
  rw [slQ]
  split_ifs with hij
  · simp [KLRAlgebra.divDiff]
  · rw [← MvPolynomial.monomial_zero', KLRAlgebra.divDiff_monomial]
    simp

section Reverse

/-- Neighbours stay neighbours from the other end. -/
theorem adjacent_rev :
    (((j.rev : Fin (m - 1)) : ℕ) = i.rev + 1 ∨ ((i.rev : Fin (m - 1)) : ℕ) = j.rev + 1) ↔
      ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_rev]
  omega

/-- The scalars of neighbours change their sign. -/
theorem slScalar_rev_of_adjacent (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    slScalar k m i.rev j.rev = -slScalar k m i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [slScalar, Fin.val_rev]
  rcases h with h | h
  · rw [if_pos (by omega), if_neg (by omega)]
  · rw [if_neg (by omega), if_pos (by omega), neg_neg]

/-- The other scalars are kept. -/
theorem slScalar_rev_of_not_adjacent (h : ¬((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1)) :
    slScalar k m i.rev j.rev = slScalar k m i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [slScalar, Fin.val_rev]
  rw [if_neg (by omega), if_neg (by omega)]

variable (i j) in
/-- From the other end an entry of `slQ` is its value at the negatives. -/
theorem evalTwo_slQ_rev (x y : A) :
    KLRAlgebra.evalTwo (slQ k m i.rev j.rev) 1 x y =
      KLRAlgebra.evalTwo (slQ k m i j) 1 (-x) (-y) := by
  by_cases h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  · rw [evalTwo_slQ_of_adjacent (adjacent_rev.2 h), evalTwo_slQ_of_adjacent h,
      slScalar_rev_of_adjacent h, slScalar_rev_of_adjacent h.symm]
    simp
  rcases eq_or_ne i j with rfl | hij
  · simp [slQ]
  · rw [evalTwo_slQ_of_not_adjacent (fun e => hij (Fin.rev_injective e))
      fun h' => h (adjacent_rev.1 h'), evalTwo_slQ_of_not_adjacent hij h,
      slScalar_rev_of_not_adjacent h]

variable (i j) in
/-- From the other end the divided difference of an entry of `slQ` changes its sign. -/
theorem divDiff_slQ_rev (x y z x' y' z' : A) :
    KLRAlgebra.divDiff (slQ k m i.rev j.rev) 1 x y z =
      -KLRAlgebra.divDiff (slQ k m i j) 1 x' y' z' := by
  by_cases h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  · rw [divDiff_slQ_of_adjacent (adjacent_rev.2 h), divDiff_slQ_of_adjacent h,
      slScalar_rev_of_adjacent h]
    simp
  · rw [divDiff_slQ_of_not_adjacent fun h' => h (adjacent_rev.1 h'), divDiff_slQ_of_not_adjacent h,
      neg_zero]

end Reverse

end FurtherTheory
