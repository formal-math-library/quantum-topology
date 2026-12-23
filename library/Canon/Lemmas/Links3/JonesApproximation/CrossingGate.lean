/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.JonesRep.PathModel

/-!
# A crossing of the path model on three consecutive vertices

The Temperley–Lieb generator `JonesRep.bigTL r 2 0` on all triples of vertices, and matrices
carried along an injective code.

* `Published3.PathModel.bigTL_mul_self`: the generator on triples satisfies `E² = 2 cos(π/r) E`.
* `Published3.PathModel.bigTL_eq_zero`: it vanishes on the triples that are no walks.
* `Published3.PathModel.crossing_mem_unitaryGroup`: if `E` is Hermitian with `E² = d E` and
  `A² + A⁻² = -d`, then `A E + A⁻¹`, replaced by the identity on basis vectors on which `E`
  vanishes, is unitary.
* `Published3.PathModel.code_mul_code`: carrying a matrix along a code respects products.
-/

namespace Published3

namespace PathModel

open JonesRep

variable {r : ℕ}

/-- The Temperley–Lieb generator on triples of vertices satisfies `E² = 2 cos(π/r) E`. -/
theorem bigTL_mul_self (r : ℕ) :
    bigTL r 2 0 le_rfl * bigTL r 2 0 le_rfl =
      (2 * Real.cos (Real.pi / r)) • bigTL r 2 0 le_rfl := by
  ext p q
  by_cases hq : (q ⟨0, by omega⟩ : ℕ) = 0
  · have h0 : ∀ s : Fin 3 → Fin r, bigTL r 2 0 le_rfl s q = 0 := fun s => by
      rw [bigTL_apply, hq, kern, weight_zero, div_zero, ite_self, ite_self]
    rw [Matrix.mul_apply, Matrix.smul_apply, h0, smul_zero]
    exact Finset.sum_eq_zero fun s _ => by rw [h0, mul_zero]
  · exact bigTL_sq_apply 0 le_rfl p q hq

/-- The entry of the generator at two triples `(x, b, x)` and `(x, b', x)` of neighbours. -/
theorem bigTL_turn {x b b' : Fin r} (hb : Adj b x) (hb' : Adj b' x) :
    bigTL r 2 0 le_rfl ![x, b', x] ![x, b, x] = √(weight r b' * weight r b) / weight r x := by
  rw [bigTL_apply, if_pos]
  · exact if_pos ⟨rfl, hb', hb⟩
  · intro j hj
    fin_cases j
    · rfl
    · exact absurd rfl hj
    · rfl

/-- The entry of the generator at the triple `(1, 2, 1)` is the loop value `2 cos(π/r)`. -/
theorem bigTL_end (hr : 3 ≤ r) :
    bigTL r 2 0 le_rfl ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]
        ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩] = 2 * Real.cos (Real.pi / r) := by
  rw [bigTL_turn ⟨by simp, by simp⟩ ⟨by simp, by simp⟩]
  have h := weight_add r 0
  rw [weight_zero, zero_add] at h
  rw [Real.sqrt_mul_self (weight_nonneg (by simp; omega)), div_eq_iff
    (weight_pos one_ne_zero (by omega)).ne']
  exact h

/-- The generator vanishes on the triples of vertices that are no walks in the line graph with the
vertices `1, …, r - 1`. -/
theorem bigTL_eq_zero {a b : Fin 3 → Fin r} (hb : ¬ ((∀ j, (b j : ℕ) ≠ 0) ∧
      ∀ j : Fin 2, (b j.castSucc : ℕ) + 1 = b j.succ ∨ (b j.succ : ℕ) + 1 = b j.castSucc)) :
    bigTL r 2 0 le_rfl a b = 0 := by
  rw [bigTL_apply]
  split_ifs with h
  · change kern r (b 0) (a 1) (b 1) (b 2) = 0
    by_cases h0 : (b 0 : ℕ) = 0
    · rw [kern, h0, weight_zero, div_zero, ite_self]
    · refine if_neg fun ⟨h1, _, h2, h3⟩ => hb ⟨fun j => ?_, fun j => ?_⟩
      · fin_cases j
        exacts [h0, h2, h1 ▸ h0]
      · fin_cases j
        · exact h3.symm
        · exact h1 ▸ h3
  · rfl

/-- If `E` is Hermitian with `E² = d E` and vanishes on the basis vectors outside of `s`, then the
matrix that is `A E + A⁻¹` on the basis vectors in `s` and the identity on the others is unitary,
for a complex number `A` of modulus one with `A² + A⁻² = -d`. -/
theorem crossing_mem_unitaryGroup {β : Type*} [Fintype β] [DecidableEq β] {E : Matrix β β ℂ}
    {A d : ℂ} (h0 : A ≠ 0) (hA : star A = A⁻¹) (hd : A ^ 2 + A⁻¹ ^ 2 = -d) (hs : star E = E)
    (hE : E * E = d • E) {s : Set β} [DecidablePred (· ∈ s)] (hn : ∀ x y, y ∉ s → E x y = 0) :
    A • E + Matrix.diagonal (fun x => if x ∈ s then A⁻¹ else 1) ∈ Matrix.unitaryGroup β ℂ := by
  have hr (c : ℂ) : E * Matrix.diagonal (fun x => if x ∈ s then c else 1) = c • E := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
    by_cases hy : y ∈ s
    · rw [if_pos hy]
    · rw [hn x y hy, mul_zero, mul_zero]
  have hstar (c : ℂ) : star (Matrix.diagonal fun x => if x ∈ s then c else 1) =
      Matrix.diagonal fun x => if x ∈ s then star c else 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    rw [Pi.star_apply, apply_ite star, star_one]
  have hl (c : ℂ) : Matrix.diagonal (fun x => if x ∈ s then c else 1) * E = c • E := by
    have h := congrArg star (hr (star c))
    rwa [star_mul, hstar, star_star, hs, star_smul, star_star, hs] at h
  have h1 : Matrix.diagonal (fun x => if x ∈ s then A⁻¹ else 1) *
      Matrix.diagonal (fun x => if x ∈ s then A else 1) = (1 : Matrix β β ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    split_ifs
    exacts [inv_mul_cancel₀ h0, one_mul 1]
  rw [Matrix.mem_unitaryGroup_iff, star_add, star_smul, hs, hstar, star_inv₀, hA, inv_inv, add_mul,
    mul_add, mul_add, smul_mul_smul_comm, mul_inv_cancel₀ h0, one_smul, smul_mul_assoc, hr,
    mul_smul_comm, hl, h1, hE, ← add_assoc, smul_smul, smul_smul, ← add_smul, ← add_smul, add_assoc,
    ← pow_two, ← pow_two, hd, add_neg_cancel, zero_smul, zero_add]

section Code

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- The entries of a matrix carried along the code `e`: those of the matrix at code words. -/
theorem code_apply (e : α ↪ β) (M : Matrix α α ℂ) (x y : β) :
    ((1 : Matrix β β ℂ).submatrix id e * M * (1 : Matrix β β ℂ).submatrix e id) x y =
      ∑ a, ∑ b, if x = e a ∧ e b = y then M a b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  by_cases hx : x = e a <;> by_cases hy : e b = y <;> simp [hx, hy]

/-- The entry at two code words of a matrix carried along the code `e`. -/
theorem code_apply_apply (e : α ↪ β) (M : Matrix α α ℂ) (a b : α) :
    ((1 : Matrix β β ℂ).submatrix id e * M * (1 : Matrix β β ℂ).submatrix e id) (e a) (e b) =
      M a b := by
  classical
  rw [code_apply, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb
    rw [if_neg fun h => hb (e.injective h.2)]
  · exact fun h => absurd (Finset.mem_univ b) h
  · intro a' _ ha
    exact Finset.sum_eq_zero fun b' _ => if_neg fun h => ha (e.injective h.1).symm
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The row of a string that is no code word is zero. -/
theorem code_apply_of_notMem_range (e : α ↪ β) (M : Matrix α α ℂ) {x : β} (hx : x ∉ Set.range e)
    (y : β) :
    ((1 : Matrix β β ℂ).submatrix id e * M * (1 : Matrix β β ℂ).submatrix e id) x y = 0 := by
  rw [code_apply]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    if_neg fun h => hx ⟨a, h.1.symm⟩

/-- Carrying matrices along a code respects products. -/
theorem code_mul_code [Fintype β] (e : α ↪ β) (M N : Matrix α α ℂ) :
    (1 : Matrix β β ℂ).submatrix id e * M * (1 : Matrix β β ℂ).submatrix e id *
        ((1 : Matrix β β ℂ).submatrix id e * N * (1 : Matrix β β ℂ).submatrix e id) =
      (1 : Matrix β β ℂ).submatrix id e * (M * N) * (1 : Matrix β β ℂ).submatrix e id := by
  classical
  have h : (1 : Matrix β β ℂ).submatrix e id * (1 : Matrix β β ℂ).submatrix id e =
      (1 : Matrix α α ℂ) := by
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, one_mul,
      Matrix.submatrix_one _ e.injective]
  calc _ = (1 : Matrix β β ℂ).submatrix id e * M *
        ((1 : Matrix β β ℂ).submatrix e id * (1 : Matrix β β ℂ).submatrix id e) * N *
          (1 : Matrix β β ℂ).submatrix e id := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc, Matrix.mul_one]

/-- Carrying matrices along a code respects conjugate transposes. -/
theorem star_code (e : α ↪ β) (M : Matrix α α ℂ) :
    star ((1 : Matrix β β ℂ).submatrix id e * M * (1 : Matrix β β ℂ).submatrix e id) =
      (1 : Matrix β β ℂ).submatrix id e * star M * (1 : Matrix β β ℂ).submatrix e id := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.mul_assoc]

end Code

end PathModel

end Published3
