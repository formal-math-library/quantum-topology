/-
The operators of a weighted cube satisfy the relations of the exterior current algebra.
-/
import Canon.Lemmas.Khovanov.CircleWeightRelations
import Canon.Lemmas.Khovanov.CurrentRelations
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The exterior current algebra on a weighted cube of circles

For a differential of Lee type the operators of `Canon.Lemmas.Khovanov.CircleWeightRelations`,
made to act on columns by transposing them, satisfy `KhovanovB.CurrentRelations`:
`e = weightRaise`, `f = weightLower`, `h` the annular degree, and the four parts of `L`.
-/

namespace KhovanovB

namespace CircleWeight

open CubeCommutes HomogeneousPart Matrix

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]
  {circ : ∀ s, X → Circ s} {w : X → ℤ} {p q : Fin n → X}
  {m Δ : Bool → Bool → Bool → ℤ}
  {L : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ}

namespace IsLeeCube

/-- The commutator of the annular degree with a homogeneous matrix. -/
theorem diagonal_comm_of_homogeneous {t : ℤ × ℤ}
    {M : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ}
    (hM : Homogeneous (biDeg circ w) t M) :
    M * diagonal (annularDeg circ w) - diagonal (annularDeg circ w) * M = t.2 • M := by
  ext x y
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : M x y = 0
  · simp [h0]
  · have h1 := congrArg Prod.snd (hM x y h0)
    simp only [biDeg, Prod.snd_add] at h1
    rw [h1]
    ring

/-- `f` commutes with the part of Lee's deformation that keeps the annular degree. -/
theorem lower_comm_keep (h : IsLeeCube circ w p q m Δ L) :
    weightLower circ w * part (biDeg circ w) (4, 0) L =
      part (biDeg circ w) (4, 0) L * weightLower circ w := by
  have e := h.comm_part (2, -2)
  rw [h.part_eq_zero (t := (2, -2) - (2, 2)) (by decide)] at e
  simpa using e

/-- `e` commutes with the part of Lee's deformation that keeps the annular degree. -/
theorem raise_comm_keep (h : IsLeeCube circ w p q m Δ L) :
    weightRaise circ w * part (biDeg circ w) (4, 0) L =
      part (biDeg circ w) (4, 0) L * weightRaise circ w := by
  have e := h.comm_part (6, 2)
  rw [h.part_eq_zero (t := (6, 2) + (2, 2)) (by decide)] at e
  simpa using e

/-- The part of Lee's deformation that keeps the annular degree squares to zero. -/
theorem keep_sq (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (4, 0) L * part (biDeg circ w) (4, 0) L = 0 := by
  have e := h.sq_part (8, 0)
  rw [h.part_eq_zero (t := (8, 0)) (by decide),
    h.part_eq_zero (t := (8, 0) - (0, -2)) (by decide),
    h.part_eq_zero (t := (8, 0) - (4, 2)) (by decide)] at e
  simpa using e

/-- `v₋₂` anticommutes with the part of Lee's deformation that keeps the annular degree. -/
theorem down_keep (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (0, -2) L * part (biDeg circ w) (4, 0) L +
      part (biDeg circ w) (4, 0) L * part (biDeg circ w) (0, -2) L = 0 := by
  have e := h.sq_part (4, -2)
  rw [h.part_eq_zero (t := (4, -2)) (by decide),
    h.part_eq_zero (t := (4, -2) - (4, 2)) (by decide)] at e
  simpa using e

/-- `v₂` anticommutes with the part of Lee's deformation that keeps the annular degree. -/
theorem keep_up (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (4, 0) L * part (biDeg circ w) (4, 2) L +
      part (biDeg circ w) (4, 2) L * part (biDeg circ w) (4, 0) L = 0 := by
  have e := h.sq_part (8, 2)
  rw [h.part_eq_zero (t := (8, 2)) (by decide),
    h.part_eq_zero (t := (8, 2) - (0, -2)) (by decide)] at e
  simpa using e

/-- **The exterior current algebra on the chains of a weighted cube**, in matrices acting on
columns. -/
theorem currentRelations (h : IsLeeCube circ w p q m Δ L) :
    CurrentRelations (weightRaise circ w)ᵀ (weightLower circ w)ᵀ
      (diagonal (annularDeg circ w))ᵀ (part (biDeg circ w) (0, 0) L)ᵀ
      (part (biDeg circ w) (0, -2) L)ᵀ (part (biDeg circ w) (4, 0) L)ᵀ
      (part (biDeg circ w) (4, 2) L)ᵀ where
  e_f := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_sub,
      weightLower_mul_weightRaise_sub h.weight]
  h_e := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_sub, ← transpose_add,
      diagonal_comm_of_homogeneous (homogeneous_weightRaise h.weight), two_smul]
  h_f := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_sub, ← transpose_add, ← transpose_neg,
      diagonal_comm_of_homogeneous (homogeneous_weightLower h.weight), neg_smul, two_smul]
  h_d₀ := by
    refine sub_eq_zero.1 ?_
    rw [← transpose_mul, ← transpose_mul, ← transpose_sub,
      diagonal_comm_of_homogeneous (homogeneous_part _ _ _), zero_smul, transpose_zero]
  h_leeZero := by
    refine sub_eq_zero.1 ?_
    rw [← transpose_mul, ← transpose_mul, ← transpose_sub,
      diagonal_comm_of_homogeneous (homogeneous_part _ _ _), zero_smul, transpose_zero]
  h_dMinus := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_sub, ← transpose_add, ← transpose_neg,
      diagonal_comm_of_homogeneous (homogeneous_part _ _ _), neg_smul, two_smul]
  h_leePlus := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_sub, ← transpose_add,
      diagonal_comm_of_homogeneous (homogeneous_part _ _ _), two_smul]
  e_d₀ := by
    rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul, h.raise_comm_part]
  f_d₀ := by
    rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul, h.lower_comm_part]
  e_leeZero := by
    rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul, h.raise_comm_keep]
  f_leeZero := by
    rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul, h.lower_comm_keep]
  e_leePlus := by
    rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul, h.raise_comm_up]
  f_dMinus := by
    rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul, h.lower_comm_down]
  e_dMinus := by
    simp only [← transpose_mul, ← transpose_sub, ← transpose_add]
    rw [transpose_eq_zero, ← neg_eq_zero, ← h.raise_down_add_lower_up]
    abel
  d₀_d₀ := by rw [← transpose_mul, h.part_sq, transpose_zero]
  dMinus_dMinus := by rw [← transpose_mul, h.down_sq, transpose_zero]
  leePlus_leePlus := by rw [← transpose_mul, h.up_sq, transpose_zero]
  leeZero_leeZero := by rw [← transpose_mul, h.keep_sq, transpose_zero]
  d₀_dMinus := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, h.part_down, transpose_zero]
  d₀_leePlus := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, h.part_up, transpose_zero]
  leeZero_dMinus := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_add, h.down_keep, transpose_zero]
  leeZero_leePlus := by
    rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, h.keep_up, transpose_zero]
  leePlus_dMinus := by
    simp only [← transpose_mul, ← transpose_add]
    rw [h.down_up, add_comm (part (biDeg circ w) (4, 0) L * part (biDeg circ w) (0, 0) L),
      neg_add_cancel, transpose_zero]

end IsLeeCube

end CircleWeight

end KhovanovB
