/-
Ways back through chains of solutions on the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LocalSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NextSigns

/-!
# Ways back

A solution with one insertion runs from a critical point on the neck of genus two to the next one.
If the term on the neck changes its sign, then there are such solutions from all critical points
whose first two signs are the same.  So in every chain there is a way back from the end of each
solution to its start, unless the term keeps its sign at exactly one of them.

## Main results

* `FurtherProofs.PropertyP.exists_turned_walk`
* `FurtherProofs.PropertyP.exists_wayBack`
-/

open Function

namespace FurtherProofs.PropertyP

variable {C : Type*} {start stop : C → ℤˣ × (Fin 3 → ℤˣ)}
  (hC : ∀ c, (start c).2 1 = (start c).2 0 ∧
    (stop c).2 = nextSigns (start c).1 (stop c).1 (start c).2)
  (hT : ∀ σ p, p 1 = p 0 → ∃ c, start c = (σ, p) ∧ (stop c).1 = -σ)
include hC hT

/-- **Solutions at which the term changes its sign** lead to all critical points with the same first
sign. -/
theorem exists_turned_walk {P Q : ℤˣ × (Fin 3 → ℤˣ)} (hP : P.2 1 = P.2 0) (hQ : Q.2 1 = Q.2 0)
    (h : P.2 0 = Q.2 0) : ∃ w, IsWalk start stop P w Q ∧ ∀ c ∈ w, (start c).1 ≠ (stop c).1 := by
  let τ : ℤˣ × (Fin 3 → ℤˣ) → ℤˣ × (Fin 3 → ℤˣ) := fun P => (-P.1, nextSigns P.1 (-P.1) P.2)
  have h1 : ∀ P : ℤˣ × (Fin 3 → ℤˣ), P.2 1 = P.2 0 → ∀ Q : ℤˣ × (Fin 3 → ℤˣ), Q.2 1 = Q.2 0 →
      P.2 0 = Q.2 0 → Q = P ∨ Q = τ P ∨ Q = τ (τ P) ∨ Q = τ (τ (τ P)) := by decide
  have h2 : ∀ P : ℤˣ × (Fin 3 → ℤˣ), P.2 1 = P.2 0 →
      ∃ c, start c = P ∧ stop c = τ P ∧ (start c).1 ≠ (stop c).1 := fun P hP => by
    obtain ⟨c, hc, hc'⟩ := hT P.1 P.2 hP
    exact ⟨c, hc, Prod.ext hc' ((hC c).2.trans (by rw [hc, hc'])), by
      rw [hc, hc', Int.units_ne_iff_eq_neg, neg_neg]⟩
  have h3 : ∀ P, (τ P).2 1 = (τ P).2 0 := fun P => rfl
  obtain ⟨c₁, h4, h4', h7⟩ := h2 P hP
  obtain ⟨c₂, h5, h5', h8⟩ := h2 (τ P) (h3 _)
  obtain ⟨c₃, h6, h6', h9⟩ := h2 (τ (τ P)) (h3 _)
  rcases h1 P hP Q hQ h with rfl | rfl | rfl | rfl
  exacts [⟨[], rfl, by simp⟩, ⟨[c₁], ⟨h4, h4'⟩, by simpa using h7⟩,
    ⟨[c₁, c₂], ⟨h4, h5.trans h4'.symm, h5'⟩, by simpa using ⟨h7, h8⟩⟩,
    ⟨[c₁, c₂, c₃], ⟨h4, h5.trans h4'.symm, h6.trans h5'.symm, h6'⟩, by simpa using ⟨h7, h8, h9⟩⟩]

omit hT in
/-- If the term keeps its sign at some solutions of a chain, then the first sign at the start of the
chain is that at the start of the first one of them, and the first sign at the end of the chain is
that at the end of the last one. -/
private theorem exists_constant {P Q : ℤˣ × (Fin 3 → ℤˣ)} {w : List C}
    (hw : IsWalk start stop P w Q) :
    ((∀ c ∈ w, (start c).1 ≠ (stop c).1) ∧ P.2 0 = Q.2 0) ∨
      (∃ c, (start c).1 = (stop c).1 ∧ (start c).2 0 = P.2 0) ∧
        ∃ c, (start c).1 = (stop c).1 ∧ (stop c).2 0 = Q.2 0 := by
  induction w generalizing P with
  | nil =>
    obtain rfl : P = Q := hw
    exact .inl ⟨by simp, rfl⟩
  | cons c w ih =>
    obtain ⟨rfl, hw⟩ := hw
    by_cases hc : (start c).1 = (stop c).1
    · refine .inr ⟨⟨c, hc, rfl⟩, ?_⟩
      rcases ih hw with h | h
      · exact ⟨c, hc, h.2⟩
      · exact h.2
    · have h1 : (stop c).2 0 = (start c).2 0 := by
        rw [(hC c).2, Int.units_ne_iff_eq_neg.1 (Ne.symm hc)]
        simp [nextSigns]
      rw [← h1]
      exact (ih hw).imp_left fun h => ⟨List.forall_mem_cons.2 ⟨hc, h.1⟩, h.2⟩

/-- **From the end of each solution in a chain there is a way back to its start**, unless the term
keeps its sign at exactly one of them. -/
theorem exists_wayBack {P Q : ℤˣ × (Fin 3 → ℤˣ)} {v : List C} (hv : IsWalk start stop P v Q)
    (hn : (v.countP fun c => (start c).1 = (stop c).1) ≠ 1) {c : C} (hc : c ∈ v) :
    ∃ w, IsWalk start stop (stop c) w (start c) := by
  have h1 : ∀ c, (stop c).2 1 = (stop c).2 0 := fun c => by rw [(hC c).2]; rfl
  by_cases h2 : (start c).1 = (stop c).1
  · have h3 : ∀ c, (start c).1 = (stop c).1 → (stop c).2 0 = -(start c).2 0 := fun c h => by
      rw [(hC c).2, h]
      simp [nextSigns]
    suffices h4 : ∃ c', (start c').1 = (stop c').1 ∧ (start c').2 0 = (stop c).2 0 by
      obtain ⟨c', hc', h4⟩ := h4
      obtain ⟨w, hw, -⟩ := exists_turned_walk hC hT (h1 c) (hC c').1 h4.symm
      obtain ⟨w', hw', -⟩ := exists_turned_walk hC hT (h1 c') (hC c).1
        (by rw [h3 c' hc', h4, h3 c h2, neg_neg])
      exact ⟨_, hw.append ((isWalk_singleton c').append hw')⟩
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hc
    obtain ⟨R, hx, rfl, hy⟩ := isWalk_append.1 hv
    rcases exists_constant hC hx with ⟨h4, -⟩ | ⟨-, c', hc', h4⟩
    · rcases exists_constant hC hy with ⟨h5, -⟩ | ⟨h5, -⟩
      · refine absurd ?_ hn
        rw [List.countP_append, List.countP_cons_of_pos (by simpa using h2),
          List.countP_eq_zero.2 (by simpa using h4), List.countP_eq_zero.2 (by simpa using h5)]
      · exact h5
    · exact ⟨c', hc', by rw [← neg_neg ((start c').2 0), ← h3 c' hc', h4, h3 c h2]⟩
  · refine (exists_turned_walk hC hT (h1 c) (hC c).1 ?_).imp fun _ => And.left
    rw [(hC c).2, Int.units_ne_iff_eq_neg.1 (Ne.symm h2)]
    simp [nextSigns]

end FurtherProofs.PropertyP
