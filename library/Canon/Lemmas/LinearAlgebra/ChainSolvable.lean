/-
Chains of continued fractions, with the chain of the coefficient `1/0` among them.
-/
import Canon.Lemmas.LinearAlgebra.ChainMatrix

/-!
# Chains with the coefficient `1/0`

A regular chain has a non-zero numerator in every tail, so none has the denominator `0`. The
chain `0, 0` has the fraction `1 / 0`, and the facts used for regular chains hold for it: its
matrix is invertible and its own inverse, it has signature `0` and Dedekind sum `0`.

## Main definitions and results

* `Matrix.IsChainSolvable a`: the chain is regular or is `0, 0`.
* `Matrix.IsChainSolvable.det_chain`, `Matrix.IsChainSolvable.inv_apply`,
  `Matrix.IsChainSolvable.dedekind`: the facts about these chains.
* `Matrix.exists_solvable_chain_fraction`: every fraction with non-zero numerator has such a
  chain.
-/

noncomputable section

namespace Matrix

/-- A regular chain, or the chain `0, 0` of the fraction `1 / 0`. -/
def IsChainSolvable {n : ℕ} (a : Fin (n + 1) → ℤ) : Prop :=
  IsChainRegular a ∨ n = 1 ∧ ∀ i, a i = 0

/-- The matrix of two zeros. -/
theorem chain_zero_zero_map : (chain fun _ : Fin 2 => (0 : ℤ)).map (Int.cast : ℤ → ℝ) =
    !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chain]

/-- The state of two zeros. -/
theorem chainState_zeros : chainState (fun _ : Fin 2 => (0 : ℤ)) = !![-1, 0; 0, 1] := by
  simp [chainState, Fin.tail_def]

variable {n : ℕ} {a : Fin (n + 1) → ℤ}

/-- The numerator is not zero. -/
theorem IsChainSolvable.state_ne_zero (h : IsChainSolvable a) : chainState a 0 0 ≠ 0 := by
  rcases h with h | ⟨rfl, h0⟩
  · exact h.1
  · obtain rfl : a = fun _ => 0 := funext h0
    simp [chainState_zeros]

/-- The determinant is the numerator. -/
theorem IsChainSolvable.det_chain (h : IsChainSolvable a) :
    (chain a).det = chainState a 0 0 := by
  rcases h with h | ⟨rfl, h0⟩
  · exact Matrix.det_chain a h
  · obtain rfl : a = fun _ => 0 := funext h0
    rw [det_fin_two, chainState_zeros]
    simp [chain]

/-- The corners of the inverse. -/
theorem IsChainSolvable.inv_apply (h : IsChainSolvable a) :
    let B := ((chain a).map (Int.cast : ℤ → ℝ))⁻¹
    B 0 0 = chainState a 1 0 / chainState a 0 0 ∧
      B (Fin.last n) (Fin.last n) = chainState a 0 1 / chainState a 0 0 ∧
      B (Fin.last n) 0 = (-1) ^ n / (chainState a 0 0 : ℝ) ∧
      B 0 (Fin.last n) = (-1) ^ n / (chainState a 0 0 : ℝ) := by
  rcases h with h | ⟨rfl, h0⟩
  · exact chain_inv_apply a h
  · obtain rfl : a = fun _ => 0 := funext h0
    have hB : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 1; 1, 0] :=
      inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    simp [chain_zero_zero_map, hB, chainState_zeros]

/-- The Dedekind sum of the chain. -/
theorem IsChainSolvable.dedekind (h : IsChainSolvable a) :
    (∑ i, (a i : ℚ)) + ((chainState a 1 0 : ℚ) + chainState a 0 1) / chainState a 0 0
        - 3 * (((chain a).map (Int.cast : ℤ → ℝ)).signature : ℚ) =
      12 * dedekindSum (Int.sign (chainState a 0 0) * chainState a 1 0)
        (chainState a 0 0).natAbs := by
  rcases h with h | ⟨rfl, h0⟩
  · exact chain_dedekind a h
  · obtain rfl : a = fun _ => 0 := funext h0
    have hs : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).signature = 0 := by
      have hH : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      set P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
      have hP : Pᵀ * !![0, 1; 1, 0] * P = diagonal ![2, -2] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply] <;> norm_num
      rw [← hH.signature_congr P (isUnit_iff_ne_zero.2 (by simp [P, det_fin_two]; norm_num)), hP,
        signature, posInertia_diagonal, negInertia_diagonal,
        Fintype.card_eq_one_iff.2 (⟨⟨0, by norm_num⟩, fun ⟨i, hi⟩ => Subtype.ext ?_⟩ :
          ∃ x : {i // (0 : ℝ) < ![2, -2] i}, ∀ y, y = x),
        Fintype.card_eq_one_iff.2 (⟨⟨1, by norm_num⟩, fun ⟨i, hi⟩ => Subtype.ext ?_⟩ :
          ∃ x : {i // (![2, -2] i : ℝ) < 0}, ∀ y, y = x)]
      · rfl
      all_goals fin_cases i <;> first | rfl | norm_num at hi
    simp [chain_zero_zero_map, hs, chainState_zeros, dedekindSum]

/-- Every fraction with non-zero numerator is, up to a common sign of its terms, that of a
solvable chain. -/
theorem exists_solvable_chain_fraction (p q : ℤ) (hp : p ≠ 0) (hpq : IsCoprime p q) :
    ∃ (l : ℕ) (a : Fin (l + 1) → ℤ), IsChainSolvable a ∧
      (chainState a 0 0 = p ∧ chainState a 1 0 = q ∨
        chainState a 0 0 = -p ∧ chainState a 1 0 = -q) := by
  by_cases hq : q = 0
  · subst hq
    refine ⟨1, fun _ => 0, Or.inr ⟨rfl, fun _ => rfl⟩, ?_⟩
    rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq) with rfl | rfl <;> simp [chainState_zeros]
  · obtain ⟨l, a, h, hs⟩ := exists_chain_fraction p q hq hp hpq
    exact ⟨l, a, Or.inl h, hs⟩

end Matrix

end
