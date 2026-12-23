/-
Natural circulations on a finite directed graph whose edges lie on closed paths.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Circulations

A circulation gives a number to every edge of a finite directed graph, so that at every vertex the
sum over the edges that start there is that over the edges that end there.  If every edge lies on a
closed path, there are positive natural circulations with the residues of any integral one.

## Main definitions

* `FurtherProofs.TautFoliation.IsCirculation s t c`: circulations.

## Main results

* `FurtherProofs.TautFoliation.exists_isCirculation_modEq`: natural circulations.
-/

open Finset

namespace FurtherProofs.TautFoliation

variable {V E R : Type*} [DecidableEq V] [Fintype E] [AddCommMonoid R]

/-- At every vertex as much starts as ends, for the edges `e` from `s e` to `t e`. -/
def IsCirculation (s t : E → V) (c : E → R) : Prop :=
  ∀ v, ∑ e with s e = v, c e = ∑ e with t e = v, c e

variable {s t : E → V}

/-- **A closed path gives a circulation**: some natural circulation is positive on an edge that lies
on a closed path. -/
theorem exists_isCirculation_pos {e : E}
    (he : Relation.ReflTransGen (fun u v => ∃ a, s a = u ∧ t a = v) (t e) (s e)) :
    ∃ n : E → ℕ, 0 < n e ∧ IsCirculation s t n := by
  classical
  have h1 : ∀ a u, ∀ r : E → V, ∑ x with r x = u, (Pi.single a 1 : E → ℕ) x =
      if u = r a then 1 else 0 := fun a u r => by
    rw [sum_filter, sum_eq_single a (fun x _ hx => by simp [Pi.single_eq_of_ne hx])
      fun h => absurd (mem_univ a) h]
    simp [eq_comm]
  -- the numbers of a path
  have hpath : ∀ {v}, Relation.ReflTransGen (fun u v => ∃ a, s a = u ∧ t a = v) (t e) v →
      ∃ n : E → ℕ, ∀ u, (∑ a with s a = u, n a) + (if u = v then 1 else 0) =
        (∑ a with t a = u, n a) + if u = t e then 1 else 0 := by
    intro v hv
    induction hv with
    | refl => exact ⟨0, fun u => by simp⟩
    | @tail b d _ ha ih =>
      obtain ⟨a, rfl, rfl⟩ := ha
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + Pi.single a 1, fun u => ?_⟩
      simp only [Pi.add_apply, sum_add_distrib, h1]
      have := hn u
      omega
  obtain ⟨n, hn⟩ := hpath he
  refine ⟨n + Pi.single e 1, by simp, fun u => ?_⟩
  simp only [Pi.add_apply, sum_add_distrib, h1]
  exact hn u

/-- **Natural circulations with prescribed residues.** -/
theorem exists_isCirculation_modEq
    (h : ∀ e, Relation.ReflTransGen (fun u v => ∃ a, s a = u ∧ t a = v) (t e) (s e)) {r : E → ℤ}
    (hr : IsCirculation s t r) {m : ℕ} (hm : 0 < m) :
    ∃ n : E → ℕ, (∀ e, 0 < n e ∧ (n e : ℤ) ≡ r e [ZMOD m]) ∧ IsCirculation s t n := by
  choose n hn hn' using fun e => exists_isCirculation_pos (h e)
  set p : E → ℕ := fun e => ∑ a, n a e
  have hp : ∀ e, 1 ≤ p e := fun e =>
    (Nat.succ_le_of_lt (hn e)).trans (single_le_sum (f := fun a => n a e) (fun _ _ => by omega)
      (mem_univ e))
  set k : ℕ := 1 + ∑ e, (r e).natAbs
  have hk : ∀ e, 0 < r e + m * k * p e := fun e => by
    have h1 : (r e).natAbs < k := Nat.lt_one_add_iff.2
      (single_le_sum (f := fun e => (r e).natAbs) (fun _ _ => by omega) (mem_univ e))
    have h2 : k ≤ m * k * p e := by
      calc k = 1 * k * 1 := by ring
        _ ≤ m * k * p e := by gcongr; exacts [hm, hp e]
    have h3 : (k : ℤ) ≤ m * k * p e := by exact_mod_cast h2
    omega
  refine ⟨fun e => (r e + m * k * p e).toNat, fun e => ⟨Int.lt_toNat.2 (hk e), ?_⟩, fun v => ?_⟩
  · rw [Int.toNat_of_nonneg (hk e).le]
    exact Int.modEq_iff_dvd.2 ⟨-(k * p e), by ring⟩
  · have e1 : ∀ u : E → V, ((∑ e with u e = v, (r e + m * k * p e).toNat : ℕ) : ℤ) =
        ∑ e with u e = v, r e + m * k * ∑ e with u e = v, (p e : ℤ) := fun u => by
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => Int.toNat_of_nonneg (hk e).le
    have e2 : ∀ u : E → V, ∑ e with u e = v, (p e : ℤ) = ∑ a, ((∑ e with u e = v, n a e : ℕ) : ℤ) :=
      fun u => by
        simp only [p]
        push_cast
        exact sum_comm
    have : ((∑ e with s e = v, (r e + m * k * p e).toNat : ℕ) : ℤ) =
        ((∑ e with t e = v, (r e + m * k * p e).toNat : ℕ) : ℤ) := by
      rw [e1, e1, hr v, e2, e2]
      simp only [hn' _ v]
    exact_mod_cast this

end FurtherProofs.TautFoliation
