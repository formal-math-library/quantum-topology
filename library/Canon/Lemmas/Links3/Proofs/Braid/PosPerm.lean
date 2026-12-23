import Canon.Braid.Perm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Basic

/-!
# Where a word of crossings carries the places

A proof of the library records, for a list of crossings, the place above the crossings to which each
place below is carried. On the places of the strands this is the inverse of the official permutation
of the braid of the word; the other places stay.

## Main results

* `Published3.Links.PosPerm.posPerm_apply`
* `Published3.Links.PosPerm.posPerm_apply_of_le`
-/

namespace Published3.Links.PosPerm

variable {n : ℕ}

/-- A braid word as a list of crossings at natural numbers. -/
def letters (w : List (Fin (n - 1) × Bool)) : List (ℕ × Bool) :=
  w.map fun x => ((x.1 : ℕ), x.2)

/-- A list of crossings between the first `n` places is the list of a braid word. -/
theorem exists_letters_eq {v : List (ℕ × Bool)} (hv : ∀ x ∈ v, x.1 + 1 < n) :
    ∃ w : List (Fin (n - 1) × Bool), letters w = v := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons x v ih =>
    obtain ⟨w, rfl⟩ := ih fun y hy => hv y (List.mem_cons_of_mem _ hy)
    have := hv x List.mem_cons_self
    exact ⟨(⟨x.1, by omega⟩, x.2) :: w, rfl⟩

/-- The official permutation of the braid of a word that begins with a letter. -/
theorem toPerm_mk_cons (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk (x :: w))) =
      Braid.BraidGroup.adjSwap n x.1 *
        Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  simp only [Braid.BraidGroup.toPerm, Braid.BraidGroup.lift_mk, FreeGroup.lift_mk, List.map_cons,
    List.prod_cons]
  obtain ⟨i, b⟩ := x
  cases b
  · simp [Braid.BraidGroup.adjSwap]
  · rfl

/-- A place of a strand is carried by the inverse of the official permutation of the braid. -/
theorem posPerm_apply (w : List (Fin (n - 1) × Bool)) (j : Fin n) :
    Canon.BraidLine.posPerm (letters w) j =
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ j := by
  induction w generalizing j with
  | nil => simp [letters, Canon.BraidLine.posPerm, Braid.BraidGroup.toPerm]
  | cons x w ih =>
    have h : Equiv.swap (x.1 : ℕ) (x.1 + 1) (j : ℕ) = Braid.BraidGroup.adjSwap n x.1 j := by
      simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    rw [toPerm_mk_cons, mul_inv_rev, Equiv.Perm.mul_apply]
    refine (congrArg (Canon.BraidLine.posPerm (letters w)) h).trans ((ih _).trans ?_)
    rw [Braid.BraidGroup.adjSwap, Equiv.swap_inv]

/-- The places without a strand stay. -/
theorem posPerm_apply_of_le (w : List (Fin (n - 1) × Bool)) {k : ℕ} (hk : n ≤ k) :
    Canon.BraidLine.posPerm (letters w) k = k := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have h := x.1.isLt
    have hs : Equiv.swap (x.1 : ℕ) (x.1 + 1) k = k :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    exact (congrArg (Canon.BraidLine.posPerm (letters w)) hs).trans ih

end Published3.Links.PosPerm
