/-
The sign of the order of unknowns and equations if systems are attached to the ends of a surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Attach

/-!
# The sign of the order of unknowns and equations

Linear equations on the cylinder with further unknowns and equations are attached to several ends of
a punctured surface. The unknowns and equations of the parts then stand in another order, which
gives a sign. It is one if the systems are attached in the order of the ends, and if the degrees and
the numbers of equations are even together.

## Main results

* `FarFloer.Taubes.attachSign_append`: systems without equations do not matter.
* `FarFloer.Taubes.attachSign_congr`: only the limits on the same side matter.
* `FarFloer.Taubes.attachSign_eq_one`: systems attached in the order of the ends.
-/

universe u

open EmbeddedContact Function

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {R : Type*} [LinearOrder R]
  {r : v.Domain → R} {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {L : List (v.Domain × CylinderSystem)}

theorem attachSign_mul_self : ∀ (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (n : ℕ),
    attachSign σ r d A n L * attachSign σ r d A n L = 1 := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons q L ih =>
    intro A n
    rw [attachSign, mul_mul_mul_comm, ih, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **Systems without equations** do not matter if they are attached after the others. -/
theorem attachSign_append {L' : List (v.Domain × CylinderSystem)}
    (hL' : ∀ q ∈ L', q.2.border.n = 0) : ∀ (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (n : ℕ),
      attachSign σ r d A n (L ++ L') = attachSign σ r d A n L := by
  induction L with
  | nil =>
    rw [List.nil_append]
    change ∀ _ _, _ = (1 : ℤ)
    induction L' with
    | nil => exact fun _ _ => rfl
    | cons q L' ih =>
      intro A n
      rw [attachSign, hL' q List.mem_cons_self, zero_mul, pow_zero, one_mul]
      exact ih (fun q' hq' => hL' q' (List.mem_cons_of_mem q hq')) _ _
  | cons q L ih => exact fun A n => congrArg (_ * ·) (ih _ _)

/-- If all the ends are negative, then only the limits at negative ends matter. -/
theorem attachSign_congr (hL : ∀ q ∈ L, σ q.1 = -1) : ∀ {A A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (n n' : ℕ), (∀ p ∈ v.punctures, σ p = -1 → A p = A' p) →
      attachSign σ r d A n L = attachSign σ r d A' n' L := by
  classical
  induction L with
  | nil => exact fun _ _ _ => rfl
  | cons q L ih =>
    intro A A' n n' hA
    have hq : σ q.1 ≠ 1 := by rw [hL q List.mem_cons_self]; decide
    rw [attachSign, attachSign, if_neg hq, if_neg hq,
      Finset.sum_congr rfl fun p hp => congrArg d (hA p (Finset.mem_filter.1 hp).1
        ((Finset.mem_filter.1 hp).2.1.trans (hL q List.mem_cons_self)))]
    refine congrArg (_ * ·) (ih (fun q' hq' => hL q' (List.mem_cons_of_mem q hq')) _ _
      fun p hp hps => ?_)
    by_cases h : p = q.1
    · rw [h, update_self, update_self]
    · rw [update_of_ne h, update_of_ne h, hA p hp hps]

section Order

variable {s : ℤˣ} (hL : L.Pairwise fun q q' => r q.1 < r q'.1)
  (hs : ∀ q ∈ L, q.1 ∈ v.punctures ∧ σ q.1 = s)
  (hd : ∀ q ∈ L, d (q.2.limit s) + (if s = 1 then (q.2.border.n : ZMod 2) else 0) = 0)

include hL hs hd

open Classical in
private theorem attachSign_eq_one_of_sum_eq_zero :
    ∀ {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {n : ℕ},
      (∀ q ∈ L, ∑ j ∈ v.punctures with (σ j = s ∧ r j < r q.1) ∧ j ∉ L.map Prod.fst, d (A j) +
        (if s = 1 then (n : ZMod 2) else 0) = 0) → attachSign σ r d A n L = 1 := by
  induction L with
  | nil => exact fun _ => rfl
  | cons q L ih =>
    intro A n h1
    rw [List.pairwise_cons] at hL
    obtain ⟨hq, hqs⟩ := hs q List.mem_cons_self
    have hqL : q.1 ∉ L.map Prod.fst := fun h => by
      obtain ⟨q', h3, h4⟩ := List.mem_map.1 h
      exact (hL.1 q' h3).ne (congrArg r h4).symm
    have h3 : v.punctures.filter (fun j => σ j = σ q.1 ∧ r j < r q.1) =
        v.punctures.filter fun j => (σ j = s ∧ r j < r q.1) ∧ j ∉ (q :: L).map Prod.fst := by
      refine Finset.filter_congr fun j _ => ?_
      rw [hqs]
      refine (and_iff_left_of_imp fun h h4 => ?_).symm
      rw [List.map_cons, List.mem_cons] at h4
      rcases h4 with rfl | h4
      · exact h.2.false
      · obtain ⟨q', h5, rfl⟩ := List.mem_map.1 h4
        exact (h.2.trans (hL.1 q' h5)).false
    have h5 : Even ((∑ j ∈ v.punctures with σ j = σ q.1 ∧ r j < r q.1, d (A j)).val +
        if σ q.1 = 1 then n else 0) := by
      rw [← ZMod.natCast_eq_zero_iff_even, h3, hqs, ← h1 q List.mem_cons_self]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [attachSign, (h5.mul_left _).neg_one_pow, one_mul]
    refine ih hL.2 (fun q' h => hs q' (List.mem_cons_of_mem q h))
      (fun q' h => hd q' (List.mem_cons_of_mem q h)) fun q' hq' => ?_
    have h4 : v.punctures.filter (fun j => (σ j = s ∧ r j < r q'.1) ∧ j ∉ L.map Prod.fst) =
        insert q.1 (v.punctures.filter fun j =>
          (σ j = s ∧ r j < r q'.1) ∧ j ∉ (q :: L).map Prod.fst) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, List.map_cons, List.mem_cons, not_or]
      by_cases h : j = q.1
      · simp only [h, true_or, iff_true]
        exact ⟨hq, ⟨hqs, hL.1 q' hq'⟩, hqL⟩
      · simp only [h, false_or, not_false_eq_true, true_and]
    have h6 := hd q List.mem_cons_self
    have h7 : ∑ j ∈ v.punctures with (σ j = s ∧ r j < r q'.1) ∧ j ∉ (q :: L).map Prod.fst,
        d (update A q.1 (q.2.limit s) j) = ∑ j ∈ v.punctures with
          (σ j = s ∧ r j < r q'.1) ∧ j ∉ (q :: L).map Prod.fst, d (A j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [update_of_ne]
        rintro rfl
        exact (Finset.mem_filter.1 hj).2.2 List.mem_cons_self
    have h2 := h1 q' (List.mem_cons_of_mem q hq')
    rw [h4, Finset.sum_insert (by simp), update_self, hqs, h7]
    split_ifs at h2 h6 ⊢
    · push_cast
      linear_combination h2 + h6
    · linear_combination h2 + h6

/-- **The order of the unknowns and equations** gives no sign if the systems are attached in the
order of the punctures, and if the degrees and the numbers of equations are even together. -/
theorem attachSign_eq_one {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {n : ℕ}
    (hA : ∀ p ∈ v.punctures, σ p = s → p ∉ L.map Prod.fst → d (A p) = 0) (hn : s = 1 → Even n) :
    attachSign σ r d A n L = 1 := by
  classical
  refine attachSign_eq_one_of_sum_eq_zero hL hs hd fun q _ => ?_
  rw [Finset.sum_eq_zero fun p hp => ?_, zero_add]
  · split_ifs with h
    · exact (ZMod.natCast_eq_zero_iff_even).2 (hn h)
    · rfl
  · obtain ⟨h1, ⟨h2, -⟩, h3⟩ := Finset.mem_filter.1 hp
    exact hA p h1 h2 h3

end Order

end FarFloer.Taubes
