/-
Transpositions of the strands of a cable as permutations of the copies.
-/
import Canon.Lasagna.Cable

/-!
# Transpositions of strands

A transposition of two copies of a component with the same direction is the action on the strands
of an involution in the product of the symmetric groups.

## Main results

* `Lasagna.exists_onStrands_eq_swap`: the involution.
-/

open Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

theorem onStrands_mulSingle_swap_inl (l : Fin m) (x y : Fin (k.1 l)) :
    CablePerm.onStrands (k := k) (Pi.mulSingle l (Equiv.swap x y, 1)) =
      Equiv.swap ⟨l, Sum.inl x⟩ ⟨l, Sum.inl y⟩ :=
  Equiv.ext fun c => by
    obtain ⟨l', c⟩ := c
    rcases eq_or_ne l' l with rfl | hne
    · rcases c with c | c <;> simp [CablePerm.onStrands, Equiv.swap_apply_def]
      split_ifs <;> simp
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp [hne])]
      rcases c with c | c <;> simp [CablePerm.onStrands, Pi.mulSingle_eq_of_ne hne]

theorem onStrands_mulSingle_swap_inr (l : Fin m) (x y : Fin (k.2 l)) :
    CablePerm.onStrands (k := k) (Pi.mulSingle l (1, Equiv.swap x y)) =
      Equiv.swap ⟨l, Sum.inr x⟩ ⟨l, Sum.inr y⟩ :=
  Equiv.ext fun c => by
    obtain ⟨l', c⟩ := c
    rcases eq_or_ne l' l with rfl | hne
    · rcases c with c | c <;> simp [CablePerm.onStrands, Equiv.swap_apply_def]
      split_ifs <;> simp
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp [hne])]
      rcases c with c | c <;> simp [CablePerm.onStrands, Pi.mulSingle_eq_of_ne hne]

theorem exists_onStrands_eq_swap {a b : Strand k} (h : a.1 = b.1)
    (hd : a.2.isLeft = b.2.isLeft) :
    ∃ τ : CablePerm k, τ * τ = 1 ∧ τ.onStrands = Equiv.swap a b := by
  obtain ⟨l, x⟩ := a
  obtain ⟨l', y⟩ := b
  obtain rfl : l = l' := h
  rcases x with x | x <;> rcases y with y | y <;> simp only [Sum.isLeft, reduceCtorEq] at hd
  · refine ⟨_, ?_, onStrands_mulSingle_swap_inl l x y⟩
    rw [← Pi.mulSingle_mul, Prod.mk_mul_mk, Equiv.swap_mul_self, mul_one]
    exact Pi.mulSingle_one l
  · refine ⟨_, ?_, onStrands_mulSingle_swap_inr l x y⟩
    rw [← Pi.mulSingle_mul, Prod.mk_mul_mk, Equiv.swap_mul_self, mul_one]
    exact Pi.mulSingle_one l

end Lasagna

end
