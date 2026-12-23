/-
The matrix and the continued fraction of a chain lengthened at its end.
-/
import Canon.Lemmas.LinearAlgebra.ChainMatrix

/-!
# A chain lengthened at its end

## Main results

* `Matrix.chainState_snoc`: the product of two by two matrices of a longer chain.
* `Matrix.chain_castSucc_castSucc`, `Matrix.chain_castSucc_last`: the matrix of a longer chain.
-/

open Matrix

namespace Matrix

variable {n : ℕ}

/-- The last term of a continued fraction multiplies the product on the right. -/
theorem chainState_snoc : ∀ {n : ℕ} (b : Fin n → ℤ) (e : ℤ),
    chainState (Fin.snoc b e : Fin (n + 1) → ℤ) = chainState b * !![e, 1; -1, 0]
  | 0, b, e => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chainState, Matrix.mul_apply, Fin.sum_univ_two, Fin.snoc]
  | n + 1, b, e => by
    have h0 : (Fin.snoc b e : Fin (n + 2) → ℤ) 0 = b 0 := by
      rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    have h1 : Fin.tail (Fin.snoc b e : Fin (n + 2) → ℤ) = Fin.snoc (Fin.tail b) e := by
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.tail, Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.tail, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.tail]
    rw [chainState, h0, h1, chainState_snoc (Fin.tail b) e, ← Matrix.mul_assoc, chainState]

/-- A shorter chain is a block of the longer one. -/
theorem chain_castSucc_castSucc (a : Fin (n + 1) → ℤ) (i j : Fin n) :
    chain a i.castSucc j.castSucc = chain (Fin.init a) i j := by
  simp [chain, Fin.init]

/-- The last component of a chain meets the one before it only. -/
theorem chain_castSucc_last (a : Fin (n + 2) → ℤ) (i : Fin (n + 1)) :
    chain a i.castSucc (Fin.last (n + 1)) = if i = Fin.last n then 1 else 0 := by
  have hne : i.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last i).ne
  simp only [chain, of_apply, if_neg hne, Fin.val_castSucc, Fin.val_last, Fin.ext_iff (a := i)]
  refine if_congr ?_ rfl rfl
  omega

end Matrix
