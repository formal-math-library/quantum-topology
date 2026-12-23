/-
The complex points of the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The complex points of `Y_n`

A chain of direct summands over `ℂ` is a chain of subspaces `L i` of dimension `i`, with `z L (i+1)`
inside `L i`: a point of the variety `Y_n` of Cautis and Kamnitzer.
-/

namespace FurtherNotions.CautisKamnitzer

open _root_.CautisKamnitzer Module

/-- Subspaces of `ℂ^{2N}` are the members of a chain, and then of exactly one, if and only if
`L i` has dimension `i`, lies in `L (i+1)` and contains `z L (i+1)`. -/
theorem existsUnique_chain_iff {N n : ℕ} (S : Fin (n + 1) → Submodule ℂ (Fin 2 × Fin N → ℂ)) :
    (∃! L : Chain ℂ N n, L.space = S) ↔ (∀ i, finrank ℂ (S i) = (i : ℕ)) ∧
      ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧ (S i.succ).map (shift ℂ N) ≤ S i.castSucc := by
  have hN : finrank ℂ (Fin 2 × Fin N → ℂ) = 2 * N := by simp [finrank_fintype_fun_eq_card]
  constructor
  · rintro ⟨L, rfl, -⟩
    refine ⟨fun i => ?_, fun i => ⟨L.le_succ i, L.map_shift_le i⟩⟩
    have h := L.rankAtStalk_quotient i ⊥
    rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, ← hN,
      ← (L.space i).finrank_quotient_add_finrank] at h
    omega
  · rintro ⟨h, hS⟩
    refine ⟨⟨S, Submodule.finrank_eq_zero.1 (h 0), fun i => (hS i).1, fun i => (hS i).2,
      fun _ => inferInstance, fun _ => inferInstance, fun i q => ?_⟩, rfl, fun L hL => Chain.ext hL⟩
    rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, ← h i,
      Submodule.finrank_quotient_add_finrank, hN]

end FurtherNotions.CautisKamnitzer
