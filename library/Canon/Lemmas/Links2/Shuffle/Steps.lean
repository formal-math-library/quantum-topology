import Canon.Lemmas.ChainFactorization.EilenbergZilber.Combinatorics
import Canon.Published2.Shuffle

/-!
# Shuffles by their steps in the first direction

A shuffle of `[p]` and `[q]` is determined by the set of its steps in the first direction, a set of
`p` of the numbers `0, …, p + q - 1`.
-/

namespace Published2.Shuffle

open Finset ChainFactorization.EilenbergZilber

variable {p q : ℕ}

/-- The shuffle with a given set `S` of steps in the first direction. -/
def ofSteps (S : Finset ℕ) (hS : S ∈ (range (p + q)).powersetCard p) : Shuffle p q :=
  have hc := mem_powersetCard.1 hS
  ⟨fun t => (⟨EZ.lv S t, Nat.lt_succ_of_le (hc.2 ▸ EZ.lv_le_card S t)⟩,
      ⟨t - EZ.lv S t, by
        have h1 := EZ.lv_le_add S (Nat.lt_succ_iff.1 t.2)
        have h2 := EZ.lv_of_subset hc.1 le_rfl
        have h3 := EZ.lv_le S t
        omega⟩),
    fun t t' h => by
      have h1 := EZ.lv_mono S h
      have h2 := EZ.lv_le_add S (x := t) (y := t') h
      have h3 := EZ.lv_le S t
      have h4 : (t : ℕ) ≤ t' := h
      exact ⟨h1, Fin.mk_le_mk.2 (by omega)⟩,
    fun t => Nat.add_sub_cancel' (EZ.lv_le S t)⟩

/-- The steps of a shuffle in the first direction. -/
def steps (s : Shuffle p q) : Finset ℕ :=
  (univ.filter fun t : Fin (p + q) => (s.1 t.castSucc).1 < (s.1 t.succ).1).map Fin.valEmbedding

/-- Membership in the set of steps. -/
theorem mem_steps (s : Shuffle p q) (t : Fin (p + q)) :
    (t : ℕ) ∈ steps s ↔ (s.1 t.castSucc).1 < (s.1 t.succ).1 := by
  simp only [steps, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨t', h, e⟩ => Fin.ext e ▸ h, fun h => ⟨t, h, rfl⟩⟩

/-- The number of steps in the first direction before a place. -/
theorem lv_steps (s : Shuffle p q) : ∀ (t : ℕ) (ht : t < p + q + 1),
    EZ.lv (steps s) t = (s.1 ⟨t, ht⟩).1 := by
  intro t
  induction t with
  | zero =>
    intro ht
    have h := s.2.2 ⟨0, ht⟩
    have h0 : EZ.lv (steps s) 0 = 0 := by simp [EZ.lv]
    change _ = 0 at h
    omega
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := mem_steps s ⟨t, by omega⟩
    have h3 := s.2.2 ⟨t, by omega⟩
    have h4 := s.2.2 ⟨t + 1, ht⟩
    have h5 := s.2.1 (Fin.mk_le_mk.2 (Nat.le_succ t) : (⟨t, by omega⟩ : Fin (p + q + 1)) ≤ ⟨t + 1, ht⟩)
    have h6 : ((s.1 ⟨t, by omega⟩).1 : ℕ) ≤ (s.1 ⟨t + 1, ht⟩).1 := h5.1
    have h7 : ((s.1 ⟨t, by omega⟩).2 : ℕ) ≤ (s.1 ⟨t + 1, ht⟩).2 := h5.2
    rw [EZ.lv_succ, h1]
    simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.lt_def] at h2 h3 h4
    split_ifs with h
    · have := h2.1 h
      omega
    · have := mt h2.2 h
      omega

/-- The steps of a shuffle are `p` of the numbers below `p + q`. -/
theorem steps_mem (s : Shuffle p q) : steps s ∈ (range (p + q)).powersetCard p := by
  have hs : steps s ⊆ range (p + q) := fun t ht => by
    obtain ⟨t', -, rfl⟩ := mem_map.1 ht
    exact mem_range.2 t'.2
  refine mem_powersetCard.2 ⟨hs, ?_⟩
  have h := lv_steps s (p + q) (Nat.lt_succ_self _)
  have h1 := s.2.2 ⟨p + q, Nat.lt_succ_self _⟩
  rw [EZ.lv_of_subset hs le_rfl] at h
  have h2 := (s.1 ⟨p + q, Nat.lt_succ_self _⟩).1.2
  have h3 := (s.1 ⟨p + q, Nat.lt_succ_self _⟩).2.2
  simp only at h1
  omega

/-- A shuffle is determined by its steps. -/
theorem ofSteps_steps (s : Shuffle p q) : ofSteps (steps s) (steps_mem s) = s := by
  refine Subtype.ext (funext fun t => Prod.ext (Fin.ext (lv_steps s t t.2)) (Fin.ext ?_))
  have h := s.2.2 t
  have h1 := lv_steps s t t.2
  change (t : ℕ) - EZ.lv (steps s) t = _
  rw [h1]
  simp only [Fin.eta]
  omega

/-- The steps of the shuffle with given steps. -/
theorem steps_ofSteps (S : Finset ℕ) (hS : S ∈ (range (p + q)).powersetCard p) :
    steps (ofSteps S hS) = S := by
  have hc := mem_powersetCard.1 hS
  have key : ∀ t : Fin (p + q), (t : ℕ) ∈ steps (ofSteps S hS) ↔ (t : ℕ) ∈ S := fun t => by
    rw [mem_steps]
    change EZ.lv S t < EZ.lv S (t + 1) ↔ _
    rw [EZ.lv_succ]
    split_ifs with h <;> simp [h]
  ext t
  by_cases ht : t < p + q
  · exact key ⟨t, ht⟩
  · exact iff_of_false (fun h => ht (mem_range.1 ((mem_powersetCard.1 (steps_mem _)).1 h)))
      fun h => ht (mem_range.1 (hc.1 h))

/-- The sign of the shuffle with given steps. -/
theorem sign_ofSteps (S : Finset ℕ) (hS : S ∈ (range (p + q)).powersetCard p) :
    (ofSteps S hS).sign = EZ.sgn p S := by
  have hc := mem_powersetCard.1 hS
  have h1 : (∑ t : Fin (p + q), if ((ofSteps S hS).1 t.castSucc).1 < ((ofSteps S hS).1 t.succ).1
      then (((ofSteps S hS).1 t.castSucc).2 : ℕ) else 0) = ∑ t ∈ S, (t - EZ.lv S t) := by
    have e : ∀ t : Fin (p + q), (if ((ofSteps S hS).1 t.castSucc).1 < ((ofSteps S hS).1 t.succ).1
        then (((ofSteps S hS).1 t.castSucc).2 : ℕ) else 0) =
        (fun t : ℕ => if t ∈ S then t - EZ.lv S t else 0) t := fun t =>
      if_congr ((mem_steps _ t).symm.trans (by rw [steps_ofSteps])) rfl rfl
    rw [sum_congr rfl fun t _ => e t,
      Fin.sum_univ_eq_sum_range (fun t : ℕ => if t ∈ S then t - EZ.lv S t else 0),
      sum_ite_mem, inter_eq_right.2 hc.1]
  have h2 : ∑ t ∈ S, (t - EZ.lv S t) + ∑ m ∈ range p, m = ∑ t ∈ S, t := by
    rw [← hc.2, ← EZ.sum_lv S fun m => m, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => Nat.sub_add_cancel (EZ.lv_le S t)
  unfold sign EZ.sgn
  rw [h1]
  exact EZ.negpow (by omega)

/-- A sum over shuffles is a sum over sets of steps. -/
theorem sum_eq_sum_steps {A : Type*} [AddCommMonoid A] (F : Shuffle p q → A) (G : Finset ℕ → A)
    (h : ∀ S hS, F (ofSteps S hS) = G S) :
    ∑ s, F s = ∑ S ∈ (range (p + q)).powersetCard p, G S :=
  sum_bij' (fun s _ => steps s) (fun S hS => ofSteps S hS) (fun s _ => steps_mem s)
    (fun _ _ => mem_univ _) (fun s _ => ofSteps_steps s) (fun S hS => steps_ofSteps S hS)
    fun s _ => by rw [← h _ (steps_mem s), ofSteps_steps]

end Published2.Shuffle
