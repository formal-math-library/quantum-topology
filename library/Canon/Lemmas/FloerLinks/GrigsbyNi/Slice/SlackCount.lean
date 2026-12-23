/-
Lemmas only: two interleaved sequences of bounded growth with a lower bound of that growth.
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bounded slack

Let the sequences `b N`, `a N`, `b (N + 1)`, ... grow by at most `p` and `q` alternately and let
`a N` grow at least as fast up to a constant.  Then only finitely many steps fall short of their
bound: eventually every step from `b N` to `a N` is exactly `p`.

## Main results

* `FloerLinks.GrigsbyNi.exists_forall_eq_add_of_slack`
-/

namespace FloerLinks.GrigsbyNi

/-- **Eventually the steps are full.** -/
theorem exists_forall_eq_add_of_slack {a b : ℕ → ℤ} {p q C : ℤ} {N₁ : ℕ}
    (hab : ∀ N, N₁ ≤ N → a N ≤ b N + p) (hba : ∀ N, N₁ ≤ N → b (N + 1) ≤ a N + q)
    (hlow : ∀ N, N₁ ≤ N → C + N * (p + q) ≤ a N) :
    ∃ N₀, N₁ ≤ N₀ ∧ ∀ N, N₀ ≤ N → a N = b N + p := by
  let s : ℕ → ℕ := fun j => (a (N₁ + j) - C - (N₁ + j : ℕ) * (p + q)).toNat
  have hs : ∀ j, (s j : ℤ) = a (N₁ + j) - C - (N₁ + j : ℕ) * (p + q) := fun j =>
    Int.toNat_of_nonneg (by have := hlow (N₁ + j) (Nat.le_add_right _ _); linarith)
  have hanti : Antitone s := antitone_nat_of_succ_le fun j => by
    have h1 := hba (N₁ + j) (Nat.le_add_right _ _)
    have h2 := hab (N₁ + j + 1) (by omega)
    have e1 := hs j
    have e2 := hs (j + 1)
    rw [show N₁ + (j + 1) = N₁ + j + 1 by omega] at e2
    push_cast at e1 e2
    exact_mod_cast (show (s (j + 1) : ℤ) ≤ s j by rw [e1, e2]; linarith)
  set j₀ := Function.argmin s
  have hj₀ : ∀ j, j₀ ≤ j → s j = s j₀ := fun j hj =>
    le_antisymm (hanti hj) (Function.argmin_le s j)
  refine ⟨N₁ + j₀ + 1, by omega, fun N hN => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = N₁ + j + 1 := ⟨N - N₁ - 1, by omega⟩
  have h1 := hba (N₁ + j) (Nat.le_add_right _ _)
  have h2 := hab (N₁ + j + 1) (by omega)
  have e1 := hs j
  have e2 := hs (j + 1)
  have heq : s (j + 1) = s j :=
    (hj₀ (j + 1) (by omega)).trans (hj₀ j (by omega)).symm
  rw [show N₁ + (j + 1) = N₁ + j + 1 by omega, heq, e1] at e2
  push_cast at e2
  linarith

end FloerLinks.GrigsbyNi
