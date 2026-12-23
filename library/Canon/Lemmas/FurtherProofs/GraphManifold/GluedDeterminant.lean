/-
The crossing matrix of a glued code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Glued
import Canon.Lemmas.FloerAnalysis.BDC.CodeOrientation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant of a glued code

The crossing matrix of a code glued from two bordered codes has a block for each piece, and the two
loops cross circles of both.  So its determinant is a combination of the determinants of the pieces,
each taken with one of its loops.

## Main definitions

* `FurtherProofs.GraphManifold.loopMatrix`: the crossing matrix of a bordered code with one loop.

## Main results

* `FurtherProofs.GraphManifold.det_fromBlocks_updateRow`: the determinant of such blocks.
* `FurtherProofs.GraphManifold.exists_det_glued`: the determinant of a glued code.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open Matrix FloerAnalysis.BDC

/-- The determinant of a matrix of two blocks that are joined by one row each. -/
theorem det_fromBlocks_updateRow {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (P : Matrix I I ℤ) (S : Matrix J J ℤ) (i : I) (j : J) (q : J → ℤ) (r : I → ℤ) :
    (fromBlocks P (updateRow 0 i q) (updateRow 0 j r) S).det =
      P.det * S.det - (updateRow P i r).det * (updateRow S j q).det := by
  set M := fromBlocks P (updateRow 0 i q) (updateRow 0 j r) S
  have hrow : M = updateRow M (Sum.inl i)
      (Sum.elim (P i) (0 : J → ℤ) + Sum.elim (0 : I → ℤ) q) := by
    refine (updateRow_eq_self M (Sum.inl i)).symm.trans (congrArg _ (funext fun k => ?_))
    rcases k with k | k <;> simp [M]
  have h₁ : updateRow M (Sum.inl i) (Sum.elim (P i) (0 : J → ℤ)) =
      fromBlocks P 0 (updateRow 0 j r) S := by
    ext (k | k) (l | l)
    · by_cases hk : k = i <;> simp [M, updateRow_apply, hk]
    · by_cases hk : k = i <;> simp [M, updateRow_apply, hk]
    · simp [M, updateRow_apply]
    · simp [M, updateRow_apply]
  have h₂ : (updateRow M (Sum.inl i) (Sum.elim (0 : I → ℤ) q)).submatrix
      (Equiv.swap (Sum.inl i) (Sum.inr j)) id =
        fromBlocks (updateRow P i r) (updateRow 0 i (S j)) 0 (updateRow S j q) := by
    ext (k | k) (l | l)
    · by_cases hk : k = i
      · simp [M, updateRow_apply, hk]
      · simp [M, updateRow_apply, hk, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hk : k = i
      · simp [M, updateRow_apply, hk]
      · simp [M, updateRow_apply, hk, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hk : k = j
      · simp [M, updateRow_apply, hk]
      · simp [M, updateRow_apply, hk, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hk : k = j
      · simp [M, updateRow_apply, hk]
      · simp [M, updateRow_apply, hk, Equiv.swap_apply_of_ne_of_ne]
  have h₃ := det_permute (Equiv.swap (Sum.inl i) (Sum.inr j))
    (updateRow M (Sum.inl i) (Sum.elim (0 : I → ℤ) q))
  rw [h₂, det_fromBlocks_zero₂₁, Equiv.Perm.sign_swap Sum.inl_ne_inr] at h₃
  rw [hrow, det_updateRow_add, h₁, det_fromBlocks_zero₁₂, h₃]
  simp

section glued

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {n g₁ g₂ G : ℕ}

/-- The rows of the crossing matrix with the loop `k`: the closed curves and this loop. -/
def loopRow {g : ℕ} (k : Fin 2) : Fin (g + 1) → Fin g ⊕ Fin 2 :=
  Fin.lastCases (Sum.inr k) Sum.inl

/-- The signed number of crossings of the closed α-curves and the loop `k` with the β-circles. -/
def loopMatrix {g : ℕ} (low : V₁ → Fin g ⊕ Fin 2) (up : V₁ → Fin (g + 1)) (ε : V₁ → ℤˣ)
    (k : Fin 2) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  of fun i j => ∑ p, if low p = loopRow k i ∧ up p = j then (ε p : ℤ) else 0

/-- The rows of a glued code by pieces, each piece with one of the loops. -/
def rowEquiv (g₁ g₂ : ℕ) : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin (g₁ + 1) ⊕ Fin (g₂ + 1) where
  toFun := Sum.elim (Sum.map Fin.castSucc Fin.castSucc)
    fun s => if s = 0 then Sum.inl (Fin.last g₁) else Sum.inr (Fin.last g₂)
  invFun := Sum.elim (Fin.lastCases (Sum.inr 0) fun i => Sum.inl (Sum.inl i))
    (Fin.lastCases (Sum.inr 1) fun i => Sum.inl (Sum.inr i))
  left_inv := by rintro ((i | i) | s) <;> [simp; simp; (fin_cases s <;> simp)]
  right_inv := by
    rintro (i | i) <;> induction i using Fin.lastCases <;> simp

/-- Exchanging the loops of the crossing matrix. -/
theorem updateRow_loopMatrix {g : ℕ} (low : V₁ → Fin g ⊕ Fin 2) (up : V₁ → Fin (g + 1))
    (ε : V₁ → ℤˣ) : updateRow (loopMatrix low up ε 0) (Fin.last g)
      (loopMatrix low up ε 1 (Fin.last g)) = loopMatrix low up ε 1 := by
  ext i j
  induction i using Fin.lastCases with
  | last => rw [updateRow_self]
  | cast i =>
    rw [updateRow_ne (Fin.castSucc_lt_last i).ne]
    simp [loopMatrix, loopRow]

/-- The curves of the first piece among its rows in a glued code. -/
theorem map_inl_eq_symm_inl (z : Fin g₁ ⊕ Fin 2) (i : Fin (g₁ + 1)) :
    Sum.map Sum.inl id z = (rowEquiv g₁ g₂).symm (Sum.inl i) ↔ z = loopRow 0 i := by
  induction i using Fin.lastCases <;> rcases z with z | z <;> simp [rowEquiv, loopRow]

/-- The curves of the first piece among the rows of the second in a glued code. -/
theorem map_inl_eq_symm_inr (z : Fin g₁ ⊕ Fin 2) (j : Fin (g₂ + 1)) :
    Sum.map Sum.inl id z = (rowEquiv g₁ g₂).symm (Sum.inr j) ↔
      j = Fin.last g₂ ∧ z = Sum.inr 1 := by
  induction j using Fin.lastCases <;> rcases z with z | z <;>
    simp [rowEquiv, (Fin.castSucc_lt_last _).ne]

/-- The curves of the second piece among the rows of the first in a glued code. -/
theorem map_inr_eq_symm_inl (z : Fin g₂ ⊕ Fin 2) (i : Fin (g₁ + 1)) :
    Sum.map Sum.inr Fin.rev z = (rowEquiv g₁ g₂).symm (Sum.inl i) ↔
      i = Fin.last g₁ ∧ z = Sum.inr 1 := by
  induction i using Fin.lastCases <;> rcases z with z | z <;>
    simp [rowEquiv, (Fin.castSucc_lt_last _).ne, Fin.rev_eq_iff]

/-- The curves of the second piece among its rows in a glued code. -/
theorem map_inr_eq_symm_inr (z : Fin g₂ ⊕ Fin 2) (j : Fin (g₂ + 1)) :
    Sum.map Sum.inr Fin.rev z = (rowEquiv g₁ g₂).symm (Sum.inr j) ↔ z = loopRow 0 j := by
  induction j using Fin.lastCases <;> rcases z with z | z <;>
    simp [rowEquiv, loopRow, Fin.rev_eq_iff]

/-- **The determinant of a glued code** by those of its pieces, with a sign that does not depend on
the signs of the crossings. -/
theorem exists_det_glued {low₁ : V₁ → Fin g₁ ⊕ Fin 2} {up₁ : V₁ → Fin (g₁ + 1)}
    {low₂ : V₂ → Fin g₂ ⊕ Fin 2} {up₂ : V₂ → Fin (g₂ + 1)} {e : V₁ ⊕ V₂ ≃ Fin n}
    {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
    {circ : Fin n × Bool → Fin G}
    (h₁ : ∀ p, circ (e (Sum.inl p), false) = a (Sum.map Sum.inl id (low₁ p)))
    (h₂ : ∀ q, circ (e (Sum.inr q), false) = a (Sum.map Sum.inr Fin.rev (low₂ q)))
    (hu : ∀ z, circ (e z, true) = b (Sum.map up₁ up₂ z)) :
    ∃ δ : ℤˣ, ∀ ε : Fin n → ℤˣ, (crossingMatrix circ ε).det = δ *
      ((loopMatrix low₁ up₁ (fun p => ε (e (Sum.inl p))) 0).det *
          (loopMatrix low₂ up₂ (fun q => ε (e (Sum.inr q))) 0).det -
        (loopMatrix low₁ up₁ (fun p => ε (e (Sum.inl p))) 1).det *
          (loopMatrix low₂ up₂ (fun q => ε (e (Sum.inr q))) 1).det) := by
  let R := a.symm.trans (rowEquiv g₁ g₂)
  let σ : Equiv.Perm (Fin G) := R.trans b
  refine ⟨Equiv.Perm.sign σ, fun ε => ?_⟩
  set C := crossingMatrix circ ε
  let M : Matrix (Fin (g₁ + 1) ⊕ Fin (g₂ + 1)) (Fin (g₁ + 1) ⊕ Fin (g₂ + 1)) ℤ :=
    of fun x y => C (R.symm x) (b y)
  have hM : M.submatrix R R = C.submatrix id σ := by
    ext i j
    simp [M, σ]
  have hdet := det_permute' σ C
  rw [← hM, det_submatrix_equiv_self] at hdet
  have hC : C.det = Equiv.Perm.sign σ * M.det := by
    rw [hdet, ← mul_assoc, Int.cast_id, Int.units_coe_mul_self, one_mul]
  set L₁ := loopMatrix low₁ up₁ fun p => ε (e (Sum.inl p))
  set L₂ := loopMatrix low₂ up₂ fun q => ε (e (Sum.inr q))
  have hentry : ∀ x y, M x y =
      (∑ p, if Sum.map Sum.inl id (low₁ p) = (rowEquiv g₁ g₂).symm x ∧ Sum.inl (up₁ p) = y then
          (ε (e (Sum.inl p)) : ℤ) else 0) +
        ∑ q, if Sum.map Sum.inr Fin.rev (low₂ q) = (rowEquiv g₁ g₂).symm x ∧
          Sum.inr (up₂ q) = y then (ε (e (Sum.inr q)) : ℤ) else 0 := fun x y => by
    simp only [M, of_apply, C, crossingMatrix_apply, Finset.sum_filter]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [h₁, h₂, hu, R, Equiv.symm_trans_apply, Equiv.symm_symm,
      EmbeddingLike.apply_eq_iff_eq, Sum.map_inl, Sum.map_inr]
  have hblock : M = fromBlocks (L₁ 0) (updateRow 0 (Fin.last g₁) (L₂ 1 (Fin.last g₂)))
      (updateRow 0 (Fin.last g₂) (L₁ 1 (Fin.last g₁))) (L₂ 0) := by
    ext (i | i) (j | j) <;> rw [hentry]
    · simp [L₁, loopMatrix, map_inl_eq_symm_inl]
    · by_cases hi : i = Fin.last g₁ <;> simp [L₂, loopMatrix, map_inr_eq_symm_inl, loopRow, hi]
    · by_cases hi : i = Fin.last g₂ <;> simp [L₁, loopMatrix, map_inl_eq_symm_inr, loopRow, hi]
    · simp [L₂, loopMatrix, map_inr_eq_symm_inr]
  rw [hC, hblock, det_fromBlocks_updateRow, updateRow_loopMatrix, updateRow_loopMatrix]

end glued

end FurtherProofs.GraphManifold
