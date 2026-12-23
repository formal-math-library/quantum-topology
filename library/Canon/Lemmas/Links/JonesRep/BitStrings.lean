/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.JonesRep.PathModel
import Mathlib.Algebra.BigOperators.Fin

/-!
# Walks on the line graph as bit strings

Aharonov, Jones and Landau first present a walk on the line graph by the list of its vertices and
then, on qubits, by a string of bits, one for each step: a step to the right is a `1` and a step to
the left a `0`.  The two presentations are equivalent.

## Main result

* `JonesRep.exists_equiv_bitStrings`: the walks of `n` steps from `1` to `ℓ` correspond to the bit
  strings of length `n` that lead from `1` to `ℓ` and never leave the graph.
-/

namespace JonesRep

/-- **Walks are bit strings.**  The walks of `n` steps from `1` to `ℓ` on the line graph with the
vertices `1, …, r - 1` correspond to the strings of `n` bits that lead from `1` to `ℓ` and remain
inside the graph at each step, where a `1` is a step to the right and a `0` a step to the left. -/
theorem exists_equiv_bitStrings (r n ℓ : ℕ) :
    ∃ e : Path r n ℓ ≃ {b : Fin n → Bool //
        (∀ j : Fin (n + 1), (1 + ∑ i with i.castSucc < j, if b i then 1 else -1 : ℤ) ∈
          Set.Ioo 0 (r : ℤ)) ∧ (1 + ∑ i, if b i then 1 else -1 : ℤ) = ℓ},
      ∀ p j, ((p.1 j : ℕ) : ℤ) = 1 + ∑ i with i.castSucc < j, if (e p).1 i then 1 else -1 := by
  have hstep (b : Fin n → Bool) (j : Fin n) :
      (∑ i with i.castSucc < j.succ, if b i then 1 else -1 : ℤ) =
        (∑ i with i.castSucc < j.castSucc, if b i then 1 else -1) + if b j then 1 else -1 := by
    have h : (Finset.univ.filter fun i : Fin n => i.castSucc < j.succ) =
        insert j (Finset.univ.filter fun i : Fin n => i.castSucc < j.castSucc) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      omega
    rw [h, Finset.sum_insert (by simp), add_comm]
  have hlast (b : Fin n → Bool) :
      (∑ i with i.castSucc < Fin.last n, if b i then 1 else -1 : ℤ) =
        ∑ i, if b i then 1 else -1 := by
    rw [Finset.filter_true_of_mem fun i _ => Fin.castSucc_lt_last i]
  let bits (p : Path r n ℓ) (i : Fin n) : Bool := (p.1 i.castSucc : ℕ) + 1 = p.1 i.succ
  have hbits (p : Path r n ℓ) (j : Fin (n + 1)) :
      ((p.1 j : ℕ) : ℤ) = 1 + ∑ i with i.castSucc < j, if bits p i then 1 else -1 := by
    induction j using Fin.induction with
    | zero => simp [p.2.1]
    | succ j ih =>
      rw [hstep, ← add_assoc, ← ih]
      have := p.2.2.2.2 j
      simp only [bits, decide_eq_true_eq]
      split_ifs <;> omega
  refine ⟨Equiv.ofBijective (fun p => ⟨bits p, fun j => ?_, ?_⟩) ⟨fun p q h => ?_, fun b => ?_⟩,
    fun p j => hbits p j⟩
  · rw [← hbits]
    have := p.2.2.2.1 j
    exact ⟨by omega, by exact_mod_cast (p.1 j).2⟩
  · rw [← hlast, ← hbits, p.2.2.1]
  · refine Subtype.ext (funext fun j => Fin.ext ?_)
    have := hbits p j
    rw [Subtype.mk.inj h, ← hbits q j] at this
    exact_mod_cast this
  · have hz (j : Fin (n + 1)) := b.2.1 j
    refine ⟨⟨fun j => ⟨(1 + ∑ i with i.castSucc < j, if b.1 i then 1 else -1 : ℤ).toNat, ?_⟩,
      ?_, ?_, fun j => ?_, fun j => ?_⟩, Subtype.ext (funext fun j => ?_)⟩
    · obtain ⟨h₁, h₂⟩ := hz j
      omega
    · simp
    · rw [Fin.val_mk, hlast, b.2.2, Int.toNat_natCast]
    · have := (hz j).1
      simp only
      omega
    · have h₁ := (hz j.castSucc).1
      have h₂ := (hz j.succ).1
      simp only [hstep] at h₂ ⊢
      split_ifs at h₂ ⊢ <;> omega
    · have h₁ := (hz j.castSucc).1
      have h₂ := (hz j.succ).1
      simp only [hstep, bits] at h₂ ⊢
      cases h : b.1 j <;> simp [h] at h₂ ⊢ <;> omega

end JonesRep
