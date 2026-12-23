import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Tensor product algebras of red strands labelled by zero

A black strand slides freely through a red strand with the label `0`, so it can be slid to the
left of all of them: when all labels are zero only the block without black strands is left.

## Main results

* `FoamCat.Webster.subsingleton_of_lam_eq_zero`: the blocks with black strands vanish.
-/

universe u v

namespace FoamCat.Webster

open KLR TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- When all labels of the red strands are zero, `T^λ` vanishes as soon as there is a black
strand. -/
theorem subsingleton_of_lam_eq_zero (hlam : ∀ m i, lam m i = 0) (hν : ν ≠ 0) :
    Subsingleton (TensorProductAlgebra Q lam ν) := by
  classical
  have hc : 0 < Multiset.card ν := Multiset.card_pos.2 hν
  suffices h : ∀ (n : ℕ) (s : StendhalTriple lam ν),
      (Finset.univ.filter fun m => (s.kappa m : ℕ) = 0).card = n → idem Q lam s = 0 from
    subsingleton_of_zero_eq_one ((sum_idem Q lam).symm.trans
      (Finset.sum_eq_zero fun s _ => h _ s rfl)).symm
  intro n
  induction n with
  | zero =>
    intro s hs
    refine idem_eq_zero_of_isViolated Q lam ⟨⟨0, hc⟩, fun m => Nat.pos_of_ne_zero fun h0 => ?_⟩
    exact Finset.notMem_empty m ((Finset.card_eq_zero.1 hs) ▸ Finset.mem_filter.2
      ⟨Finset.mem_univ m, h0⟩)
  | succ n ih =>
    intro s hs
    let S := Finset.univ.filter fun m => (s.kappa m : ℕ) = 0
    have hne : S.Nonempty := Finset.card_pos.1 (show 0 < S.card by rw [hs]; exact n.succ_pos)
    let m := S.max' hne
    have hm : (s.kappa m : ℕ) = 0 := (Finset.mem_filter.1 (S.max'_mem hne)).2
    have hpos : ∀ m', m < m' → 1 ≤ (s.kappa m' : ℕ) := fun m' h => Nat.pos_of_ne_zero fun h0 =>
      not_lt.2 (S.le_max' m' (Finset.mem_filter.2 ⟨Finset.mem_univ m', h0⟩)) h
    let one : Fin (Multiset.card ν + 1) := ⟨1, Nat.succ_lt_succ hc⟩
    let t : StendhalTriple lam ν := ⟨s.seq, ⟨Function.update s.kappa m one, fun a b hab => by
      by_cases ha : a = m <;> by_cases hb : b = m
      · subst ha hb; exact le_rfl
      · subst ha
        rw [Function.update_self, Function.update_of_ne hb]
        exact hpos b (lt_of_le_of_ne hab (Ne.symm hb))
      · subst hb
        rw [Function.update_self, Function.update_of_ne ha]
        exact Fin.le_def.2 ((Fin.le_def.1 (s.kappa.monotone hab)).trans (hm.le.trans zero_le_one))
      · rw [Function.update_of_ne ha, Function.update_of_ne hb]
        exact s.kappa.monotone hab⟩⟩
    have hst : s.Step m t :=
      ⟨rfl, by show (Function.update (s.kappa : Fin l → _) m one m : ℕ) = _
               rw [Function.update_self, hm],
        fun m' h => Function.update_of_ne h _ _⟩
    have ht : idem Q lam t = 0 := by
      refine ih t ?_
      have he : (Finset.univ.filter fun m' => (t.kappa m' : ℕ) = 0) = S.erase m := by
        ext m'
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
        show _ ∧ ((Function.update (s.kappa : Fin l → _) m one m' : Fin _) : ℕ) = 0 ↔ _
        by_cases h : m' = m
        · subst h; simp [one]
        · simp [h]
      rw [he, Finset.card_erase_of_mem (S.max'_mem hne), show S.card = n + 1 from hs]
      omega
    have h1 := congrArg (mk Q lam) (StendhalAlgebra.down_mul_up Q lam hst)
    rw [hlam, pow_zero, one_mul, map_mul, ← StendhalAlgebra.idem_mul_up Q lam hst, map_mul] at h1
    exact h1.symm.trans (by
      show mk Q lam _ * (idem Q lam t * mk Q lam _) = 0
      rw [ht, zero_mul, mul_zero])

end FoamCat.Webster
