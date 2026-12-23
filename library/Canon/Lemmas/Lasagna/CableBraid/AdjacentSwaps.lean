/-
Permutations of the copies of a cable are products of swaps of neighbours.
-/
import Canon.Lasagna.Cable
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.GroupTheory.Perm.Sign

/-!
# Adjacent swaps of the copies of a cable

A set of permutations of the copies of a cable that is closed under products and contains, for
every component and either direction, the swaps of neighbouring copies contains all permutations.

## Main results

* `Lasagna.CablePerm.eq_top_of_adjacent_swaps`: the statement.
-/

open Equiv

namespace Lasagna.CablePerm

/-- Membership of all permutations of `n` points follows from that of the adjacent swaps. -/
private theorem comap_eq_top {G : Type*} [MulOneClass G] (S : Submonoid G) {n : ℕ}
    (f : Perm (Fin n) →* G)
    (h : ∀ (x : ℕ) (hx : x + 1 < n), f (swap (⟨x, by omega⟩ : Fin n) ⟨x + 1, hx⟩) ∈ S) :
    S.comap f = ⊤ := by
  rcases n with _ | n
  · exact (Submonoid.eq_top_iff' _).2 fun σ => by
      rw [Subsingleton.elim σ 1]
      exact one_mem _
  · rw [eq_top_iff, ← Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i (by omega)

/-- **Adjacent swaps generate the permutations of the copies of a cable.** -/
theorem eq_top_of_adjacent_swaps {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (S : Submonoid (CablePerm k))
    (hl : ∀ (i : Fin m) (x : ℕ) (h : x + 1 < k.1 i),
      Pi.mulSingle i ((swap (⟨x, by omega⟩ : Fin (k.1 i)) ⟨x + 1, h⟩), 1) ∈ S)
    (hr : ∀ (i : Fin m) (x : ℕ) (h : x + 1 < k.2 i),
      Pi.mulSingle i (1, swap (⟨x, by omega⟩ : Fin (k.2 i)) ⟨x + 1, h⟩) ∈ S) :
    S = ⊤ := by
  classical
  refine (Submonoid.eq_top_iff' _).2 fun σ => Submonoid.pi_mem_of_mulSingle_mem σ fun i => ?_
  let ι : Perm (Fin (k.1 i)) × Perm (Fin (k.2 i)) →* CablePerm k :=
    MonoidHom.mulSingle (fun j => Perm (Fin (k.1 j)) × Perm (Fin (k.2 j))) i
  have h₁ := comap_eq_top S (ι.comp (MonoidHom.inl _ _)) (hl i)
  have h₂ := comap_eq_top S (ι.comp (MonoidHom.inr _ _)) (hr i)
  have g₁ : ι ((σ i).1, 1) ∈ S := h₁.ge (Submonoid.mem_top (σ i).1)
  have g₂ : ι (1, (σ i).2) ∈ S := h₂.ge (Submonoid.mem_top (σ i).2)
  have h := mul_mem g₁ g₂
  rw [← map_mul] at h
  simpa [ι] using h

end Lasagna.CablePerm
