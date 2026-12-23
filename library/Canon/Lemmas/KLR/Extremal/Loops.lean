import Canon.Lemmas.KLR.Extremal.Homogeneous

/-!
# Loops of one strand around others

The last strand moves to the left end, gets its dots and moves back to some place. This file gives
the labels and the degree of this loop.

## Main definitions

* `KLR.Extremal.pairSum`: the pairing of the first labels of a sequence with a label.

## Main results

* `KLR.Extremal.loop_mem_grading`: the degree.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

variable {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I} {i : I}

/-- A strand that moves to the right is reflected to one that moves to the left. -/
theorem psi_nilCyc (p : ℕ) : psi Q ν (nilCyc (tau Q ν) p) = nilCycUp (tau Q ν) p := by
  induction p with
  | zero => exact psi_one Q
  | succ p ih => rw [nilCyc_succ, psi_mul, psi_tau, ih, nilCycUp_succ]

/-- The first strand moves to the right. -/
theorem nilCyc_mul_idem_insertSeq (s : Seq ν) (t : Seq ({i} : Multiset I)) {p : ℕ}
    (hp : p ≤ Multiset.card ν) :
    nilCyc (tau Q (ν + {i})) p * idem Q (insertSeq s 0 t) =
      idem Q (insertSeq s p t) * nilCyc (tau Q (ν + {i})) p := by
  have h := idem_mul_nilCyc_tau Q (μ := ν + {i}) (q := 0) (r := p)
    (by rw [Multiset.card_add, Multiset.card_singleton]; omega) (i := insertSeq s 0 t)
    (j := insertSeq s p t) (fun q => by
      rw [label_insertSeq s hp, label_insertSeq s (Nat.zero_le _), Multiset.card_singleton]
      split_ifs <;> first | rfl | omega | (congr 1; omega))
  simp only [zero_add] at h
  exact h.symm

/-- A strand moves to the left end. -/
theorem nilCycUp_mul_idem_insertSeq (s : Seq ν) (t : Seq ({i} : Multiset I)) {p : ℕ}
    (hp : p ≤ Multiset.card ν) :
    nilCycUp (tau Q (ν + {i})) p * idem Q (insertSeq s p t) =
      idem Q (insertSeq s 0 t) * nilCycUp (tau Q (ν + {i})) p := by
  have h := congrArg (psi Q _) (nilCyc_mul_idem_insertSeq (Q := Q) s t hp)
  rw [psi_mul, psi_mul, psi_nilCyc, psi_idem, psi_idem] at h
  exact h.symm

/-- **A loop**: the last strand moves to the left end, gets its dots and moves back to some
place. -/
theorem loop_mul_idem_append (lam : I → ℕ) (s : Seq ν) (t : Seq ({i} : Multiset I)) (p : ℕ) :
    nilCyc (tau Q (ν + {i})) p * turn Q lam ν i * idem Q (s.append t) =
      nilCyc (tau Q (ν + {i})) p * idem Q (insertSeq s 0 t) *
        (dotAt Q (ν + {i}) 0 ^ lam i * idem Q (insertSeq s 0 t)) *
          (nilCycUp (tau Q (ν + {i})) (Multiset.card ν) *
            idem Q (insertSeq s (Multiset.card ν) t)) := by
  have h := nilCycUp_mul_idem_insertSeq (Q := Q) s t le_rfl
  calc _ = nilCyc (tau Q (ν + {i})) p * (dotAt Q (ν + {i}) 0 ^ lam i *
        (nilCycUp (tau Q (ν + {i})) (Multiset.card ν) *
          idem Q (insertSeq s (Multiset.card ν) t))) := by
        rw [turn, insertSeq_card]
        simp only [mul_assoc]
        rw [splitIdem_mul_idem_append]
    _ = _ := by
        have h1 : idem Q (insertSeq s 0 t) * (dotAt Q (ν + {i}) 0 ^ lam i *
            idem Q (insertSeq s 0 t)) = dotAt Q (ν + {i}) 0 ^ lam i * idem Q (insertSeq s 0 t) := by
          rw [dotAt_pow_mul_idem_comm, ← mul_assoc, idem_mul_idem]
        rw [mul_assoc (nilCyc _ _) (idem _ _), h1, h, mul_assoc, mul_assoc,
          ← mul_assoc (idem Q _) (idem Q _), idem_mul_idem]

/-- Two neighbours are exchanged. -/
theorem insertSeq_succ_swap (s : Seq ν) (t : Seq ({i} : Multiset I)) {p : ℕ}
    (hp : p < Multiset.card ν) (hp' : p < Multiset.card (ν + {i}) - 1) :
    (insertSeq s (p + 1) t).swap ⟨p, hp'⟩ = insertSeq s p t := ext_label fun q => by
  rw [label_swap, label_insertSeq s hp, label_insertSeq s hp.le, Multiset.card_singleton]
  dsimp only
  rcases eq_or_ne q p with rfl | h1
  · rw [Equiv.swap_apply_left]
    simp
  rcases eq_or_ne q (p + 1) with rfl | h2
  · rw [Equiv.swap_apply_right]
    simp
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    split_ifs <;> first | rfl | omega

variable (c : I → I → ℤ)

/-- The pairing of the first labels of a sequence with `i`. -/
def pairSum (i : I) (s : Seq ν) (p : ℕ) : ℤ :=
  ∑ a ∈ Finset.range p, (label s a).elim 0 fun x => c x i

/-- The pairing of all labels. -/
theorem pairSum_card (s : Seq ν) :
    pairSum c i s (Multiset.card ν) = (ν.map fun x => c x i).sum := by
  rw [pairSum, ← Fin.sum_univ_eq_sum_range (fun a => (label s a).elim 0 fun x => c x i)]
  conv_rhs => rw [← s.2, Multiset.map_map]
  exact Finset.sum_congr rfl fun a _ => by rw [label_of_lt s a.isLt]; rfl

/-- The degree of a strand that moves to the left end. -/
theorem nilCycUp_mul_idem_mem_grading (s : Seq ν) (t : Seq ({i} : Multiset I)) {p : ℕ}
    (hp : p ≤ Multiset.card ν) : nilCycUp (tau Q (ν + {i})) p * idem Q (insertSeq s p t) ∈
      grading c Q (ν + {i}) (-pairSum c i s p) := by
  induction p with
  | zero =>
    exact (one_mul (idem Q (insertSeq s 0 t))).symm ▸ idem_mem_grading c Q _ _
  | succ p ih =>
    have hp' : p < Multiset.card (ν + {i}) - 1 := by
      rw [Multiset.card_add, Multiset.card_singleton]
      omega
    have hl : ∀ q, label (insertSeq s (p + 1) t) q = if q < p + 1 then label s q else
        if q < p + 1 + 1 then label t (q - (p + 1)) else label s (q - 1) := fun q => by
      rw [label_insertSeq s hp, Multiset.card_singleton]
    have h2 : c (insertSeq s (p + 1) t (lo ⟨p, hp'⟩)) (insertSeq s (p + 1) t (hi ⟨p, hp'⟩)) =
        (label s p).elim 0 fun x => c x i := by
      have h3 : some (insertSeq s (p + 1) t (lo ⟨p, hp'⟩)) = label s p := by
        rw [← label_of_lt _ (Fin.isLt _)]
        exact (hl p).trans (if_pos (by omega))
      have h4 : insertSeq s (p + 1) t (hi ⟨p, hp'⟩) = i := by
        refine Option.some_injective _ ?_
        rw [← label_of_lt _ (Fin.isLt _)]
        refine (hl (p + 1)).trans ?_
        rw [if_neg (by omega), if_pos (by omega), Nat.sub_self, label_of_lt t (by simp)]
        exact congrArg some (Multiset.mem_singleton.1 (t.mem _))
      rw [← h3, h4]
      rfl
    rw [nilCycUp_succ, mul_assoc, tau_of_lt Q hp', crossSum_mul_idem, ← idem_mul_cross,
      insertSeq_succ_swap s t hp, ← mul_assoc, pairSum, Finset.sum_range_succ, neg_add, ← h2]
    exact mul_mem_grading c Q _ (ih (by omega)) (cross_mem_grading c Q _ _ _)

/-- **The degree of a loop**: the last strand moves to the left end, gets its dots and moves back to
some place. -/
theorem loop_mem_grading (hc : ∀ i j, c i j = c j i) {lam : I → ℕ} (s : Seq ν)
    (t : Seq ({i} : Multiset I)) {p : ℕ} (hp : p ≤ Multiset.card ν) :
    nilCyc (tau Q (ν + {i})) p * turn Q lam ν i * idem Q (s.append t) ∈
      grading c Q (ν + {i}) (lam i * c i i - (ν.map fun x => c x i).sum - pairSum c i s p) := by
  have h1 := psi_mem_grading Q c hc (nilCycUp_mul_idem_mem_grading (Q := Q) c s t hp)
  rw [← psi_nilCyc, psi_mul, psi_psi, psi_idem, ← nilCyc_mul_idem_insertSeq s t hp] at h1
  have h2 : dotAt Q (ν + {i}) 0 ^ lam i * idem Q (insertSeq s 0 t) ∈
      grading c Q (ν + {i}) (lam i * c i i) := by
    have h3 : 0 < Multiset.card (ν + {i}) := by simp
    have h4 : insertSeq s 0 t ⟨0, h3⟩ = i := by
      refine Option.some_injective _ ?_
      rw [← label_of_lt, label_insertSeq s (Nat.zero_le _), if_neg (lt_irrefl 0), if_pos (by simp),
        label_of_lt t (by simp)]
      exact congrArg some (Multiset.mem_singleton.1 (t.mem _))
    rw [dotAt_of_lt Q h3]
    have h5 := dotSum_pow_mul_idem_mem_grading Q c ⟨0, h3⟩ (lam i) (insertSeq s 0 t)
    rwa [h4] at h5
  rw [loop_mul_idem_append lam s t p, ← pairSum_card c s]
  have h3 := mul_mem_grading c Q _ (mul_mem_grading c Q _ h1 h2)
    (nilCycUp_mul_idem_mem_grading (Q := Q) c s t le_rfl)
  convert h3 using 2
  ring

end KLR.Extremal
