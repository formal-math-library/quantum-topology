/-
The operators of the six-vertex model on the states of an infinite chain.
-/
import Canon.Lemmas.TemperleyLieb.VertexModel
import Canon.Published2.TemperleyLieb.SpinChain

/-!
# The operators of the six-vertex model

The proofs about the standard modules of the Temperley–Lieb algebra let the operators of the
six-vertex model act on the functions of the states of an infinite chain of spins
(`TemperleyLieb.VertexModel.T`), the official ones act on those of a chain of `n` spins.  The
operator of the proofs changes only two neighbouring spins.  On each finite part of the chain that
has these two it is the official operator.
-/

namespace Published2.Links.TemperleyLieb

open _root_.TemperleyLieb (VertexModel.T VertexModel.flip VertexModel.T_apply
  VertexModel.flip_of_ne)

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The first `n` spins of a state of the infinite chain; `true` is the state `0` of a spin. -/
def firstSpins (n : ℕ) (s : ℕ → Bool) : Fin n → Fin 2 := fun k => if s k then 0 else 1

/-- The state of the infinite chain with the first spins `w` and the other spins of `s`. -/
def withSpins (s : ℕ → Bool) (w : Fin n → Fin 2) : ℕ → Bool := fun k =>
  if h : k < n then decide (w ⟨k, h⟩ = 0) else s k

/-- **The operator of the proofs on two neighbouring spins is the official one** on the first `n`
spins, for every `n` for which these include the two, and for every state of the other spins. -/
theorem T_apply_eq_spinOperator (u v : R) (i : ℕ) (h : i + 1 < n) (f : (ℕ → Bool) → R)
    (s : ℕ → Bool) :
    VertexModel.T u v i f s = Published2.TemperleyLieb.spinOperator u v i h
      (fun w => f (withSpins s w)) (firstSpins n s) := by
  have h1 (a b : Bool) : (if a then (0 : Fin 2) else 1) = (if b then 0 else 1) ↔ a = b := by
    cases a <;> cases b <;> simp
  have h2 (a : Bool) : (if a then (0 : Fin 2) else 1) = 0 ↔ a = true := by cases a <;> simp
  have hs : withSpins s (firstSpins n s) = s := by
    funext k
    by_cases hk : k < n <;> simp [withSpins, firstSpins, hk, h2]
  have hf : withSpins s (firstSpins n s ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩) =
      VertexModel.flip s i := by
    funext k
    by_cases hk : k < n
    · simp only [withSpins, hk, firstSpins, VertexModel.flip, Function.comp_apply,
        Equiv.swap_apply_def]
      split_ifs <;> simp_all
    · simp [withSpins, hk, VertexModel.flip_of_ne s (i := i) (x := k) (by omega) (by omega)]
  change _ = if firstSpins n s _ = firstSpins n s _ then 0 else
    (if firstSpins n s _ = 0 then u else v) * f (withSpins s (firstSpins n s)) + f (withSpins s _)
  rw [hs, hf, VertexModel.T_apply]
  simp only [firstSpins, h1, h2]

end Published2.Links.TemperleyLieb
