/-
Chains of directed arcs joined head to tail.
-/
import Canon.Lemmas.RibbonGraph.Merge

/-!
# Chains of directed arcs

When curves are joined end to end along a matching of their ends which pairs heads with tails, the
curves of each chain are run through in one direction.  The curve of a chain, run through
forwards, is near each of its times one of the given curves.

## Main definitions

* `FurtherTheorems.SLnInjective.IsDirected`: heads are matched with tails.
* `FurtherTheorems.SLnInjective.fwd`: the curves of a chain, in the order of their direction.
* `FurtherTheorems.SLnInjective.line`: the curve of a chain.

## Main results

* `FurtherTheorems.SLnInjective.line_eventuallyEq`: it is one of the given curves near each time.
* `FurtherTheorems.SLnInjective.mate_fwd`: consecutive curves are joined.
-/

open Set Filter RibbonGraphB RibbonGraphB.Chain
open scoped Topology

namespace FurtherTheorems.SLnInjective

variable {P : Type*} {E : Type*}

/-- The matching pairs heads, the ends `true`, with tails, the ends `false`. -/
def IsDirected (M : Matching P) : Prop :=
  ∀ x, M.mate x ≠ x → (M.mate x).2 = !x.2

variable [Finite P] {M : Matching P}

/-- All curves of a chain are run through in the direction of the first one. -/
theorem IsDirected.piece_snd (hM : IsDirected M) (R : M.Chain) {j : ℕ} (hj : j < M.len R) :
    (M.piece R j).2 = (M.start R).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := hM _ (M.mate_turn_piece_ne (R := R) (j := j) (Or.inl hj))
    rw [M.piece_succ, h, turn_snd, Bool.not_not, ih (by omega)]

variable (M)

/-- The `j`-th curve of a chain in the order of the direction of its curves. -/
noncomputable def fwd (R : M.Chain) (j : ℕ) : P :=
  (M.piece R (if (M.start R).2 then M.len R - 1 - j else j)).1

/-- The curve of a chain, run through in the direction of its curves. -/
noncomputable def line (γ : P → ℝ → E) (R : M.Chain) (s : ℝ) : E :=
  M.merged γ R (if (M.start R).2 then 1 - s else s)

variable {M}

/-- The `j`-th curve of a chain as a curve of the walk along the chain. -/
theorem IsDirected.exists_piece_eq (hM : IsDirected M) (R : M.Chain) {j : ℕ} (hj : j < M.len R) :
    M.piece R (if (M.start R).2 then M.len R - 1 - j else j) = (fwd M R j, (M.start R).2) := by
  refine Prod.ext rfl (hM.piece_snd R ?_)
  split_ifs <;> omega

/-- Near each of its times the curve of a chain is one of the given curves, run through `L` times
as fast. -/
theorem line_eventuallyEq (hM : IsDirected M) {γ : P → ℝ → E} (hγ : M.Fits γ) (R : M.Chain)
    {j : ℕ} (hj : j < M.len R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 ((j + u) / (M.len R : ℝ)),
      line M γ R s = γ (fwd M R j) ((M.len R : ℝ) * s - j) := by
  have hL : (0 : ℝ) < M.len R := by exact_mod_cast M.len_pos R
  have hp := hM.exists_piece_eq R hj
  rcases hd : (M.start R).2 with _ | _
  · rw [hd] at hp
    filter_upwards [hγ.merged_eventually_eq_piece R hj hu] with s hs
    simp only [Bool.false_eq_true, if_false] at hp
    rw [line, hd, if_neg (by simp), hs, hp]
    simp [trav]
  · rw [hd] at hp
    simp only [if_true] at hp
    have hj' : M.len R - 1 - j < M.len R := by omega
    have hcast : ((M.len R - 1 - j : ℕ) : ℝ) = (M.len R : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have h1 := hγ.merged_eventually_eq_piece R hj' (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 : (((M.len R - 1 - j : ℕ) : ℝ) + (1 - u)) / (M.len R : ℝ) =
        1 - (j + u) / (M.len R : ℝ) := by
      rw [hcast]; field_simp; ring
    rw [h2] at h1
    have h3 : Tendsto (fun s : ℝ => 1 - s) (𝓝 ((j + u) / (M.len R : ℝ)))
        (𝓝 (1 - (j + u) / (M.len R : ℝ))) := tendsto_const_nhds.sub tendsto_id
    filter_upwards [h3.eventually h1] with s hs
    rw [line, hd, if_pos rfl, hs, hp, trav, if_pos rfl, hcast]
    congr 1
    ring

/-- The curve of a chain at a time of its `j`-th curve. -/
theorem line_apply (hM : IsDirected M) {γ : P → ℝ → E} (hγ : M.Fits γ) (R : M.Chain)
    {j : ℕ} (hj : j < M.len R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    line M γ R ((j + u) / (M.len R : ℝ)) = γ (fwd M R j) u := by
  have hL : (M.len R : ℝ) ≠ 0 := by exact_mod_cast (M.len_pos R).ne'
  rw [(line_eventuallyEq hM hγ R hj hu).self_of_nhds]
  congr 1
  field_simp
  ring

/-- The curve of a cycle has period `1`. -/
theorem line_add_one {γ : P → ℝ → E} {R : M.Chain} (h : ¬M.IsPath R) (s : ℝ) :
    line M γ R (s + 1) = line M γ R s := by
  unfold line
  split_ifs
  · rw [← Matching.merged_add_one h (1 - (s + 1))]
    congr 1
    ring
  · exact Matching.merged_add_one h s

/-- The curves of a chain are pairwise different. -/
theorem fwd_injective (R : M.Chain) {i j : ℕ} (hi : i < M.len R) (hj : j < M.len R)
    (h : fwd M R i = fwd M R j) : i = j := by
  unfold fwd at h
  have := M.piece_fst_injective R (by split_ifs <;> omega) (by split_ifs <;> omega) h
  split_ifs at this <;> omega

/-- Different chains consist of different curves. -/
theorem chain_eq_of_fwd_eq {R R' : M.Chain} {i j : ℕ} (h : fwd M R i = fwd M R' j) : R = R' :=
  M.eq_of_piece_fst_eq h

/-- Every curve lies on a chain. -/
theorem exists_fwd_eq (p : P) : ∃ R, ∃ j < M.len R, fwd M R j = p := by
  obtain ⟨R, j, hj, h⟩ := M.exists_piece_fst p
  rcases hd : (M.start R).2 with _ | _
  · exact ⟨R, j, hj, by rw [fwd, hd, if_neg (by simp), h]⟩
  · refine ⟨R, M.len R - 1 - j, by omega, ?_⟩
    rw [fwd, hd, if_pos rfl, show M.len R - 1 - (M.len R - 1 - j) = j by omega, h]

/-- The head of a curve of a chain is unmatched at the end of a path only; otherwise it is matched
with the tail of the next curve, or of the first one at the end of a cycle. -/
theorem mate_fwd (hM : IsDirected M) (R : M.Chain) {j : ℕ} (hj : j < M.len R) :
    (j + 1 < M.len R ∧ M.mate (fwd M R j, true) = (fwd M R (j + 1), false)) ∨
      (j + 1 = M.len R ∧ ¬M.IsPath R ∧ M.mate (fwd M R j, true) = (fwd M R 0, false)) ∨
      (j + 1 = M.len R ∧ M.IsPath R ∧ M.mate (fwd M R j, true) = (fwd M R j, true)) := by
  have hL := M.len_pos R
  have hp := hM.exists_piece_eq R hj
  have hp0 := hM.exists_piece_eq R hL
  rcases hd : (M.start R).2 with _ | _
  · rw [hd] at hp hp0
    simp only [Bool.false_eq_true, if_false] at hp hp0
    have ht : turn (M.piece R j) = (fwd M R j, true) := by rw [hp]; rfl
    rcases Nat.lt_or_ge (j + 1) (M.len R) with h | h
    · refine Or.inl ⟨h, ?_⟩
      have hp1 := hM.exists_piece_eq R h
      rw [hd] at hp1
      simp only [Bool.false_eq_true, if_false] at hp1
      rw [← ht, ← M.piece_succ, hp1]
    · have hj1 : j + 1 = M.len R := by omega
      by_cases hR : M.IsPath R
      · refine Or.inr (Or.inr ⟨hj1, hR, ?_⟩)
        have := M.mate_turn_piece_last hR
        rwa [show M.len R - 1 = j by omega, ht] at this
      · refine Or.inr (Or.inl ⟨hj1, hR, ?_⟩)
        have h1 := M.piece_add_len hR 0
        rw [zero_add, ← hj1, M.piece_succ, ht, hp0] at h1
        exact h1
  · rw [hd] at hp hp0
    simp only [if_true] at hp hp0
    rcases Nat.lt_or_ge (j + 1) (M.len R) with h | h
    · refine Or.inl ⟨h, ?_⟩
      have hp1 := hM.exists_piece_eq R h
      rw [hd] at hp1
      simp only [if_true] at hp1
      have h2 := M.piece_succ R (M.len R - 1 - (j + 1))
      rw [show M.len R - 1 - (j + 1) + 1 = M.len R - 1 - j by omega, hp, hp1] at h2
      rw [h2, M.mate_mate]
      rfl
    · have hj1 : j + 1 = M.len R := by omega
      have hj0 : M.len R - 1 - j = 0 := by omega
      rw [hj0] at hp
      by_cases hR : M.IsPath R
      · refine Or.inr (Or.inr ⟨hj1, hR, ?_⟩)
        rw [← hp]
        exact hR
      · refine Or.inr (Or.inl ⟨hj1, hR, ?_⟩)
        have h1 := M.piece_add_len hR 0
        rw [Nat.sub_zero] at hp0
        rw [zero_add, show M.len R = M.len R - 1 + 1 by omega, M.piece_succ, hp, hp0] at h1
        rw [← h1, M.mate_mate]
        rfl

/-- The tail of the first curve of a path is unmatched. -/
theorem mate_fwd_zero (hM : IsDirected M) {R : M.Chain} (hR : M.IsPath R) :
    M.mate (fwd M R 0, false) = (fwd M R 0, false) := by
  have hp := hM.exists_piece_eq R (M.len_pos R)
  rcases hd : (M.start R).2 with _ | _
  · rw [hd] at hp
    simp only [Bool.false_eq_true, if_false] at hp
    rw [← hp]
    exact hR
  · rw [hd] at hp
    simp only [if_true, Nat.sub_zero] at hp
    have h := M.mate_turn_piece_last hR
    rwa [hp] at h

/-- A curve of a chain with an unmatched tail is the first one of a path. -/
theorem eq_zero_of_mate_eq (hM : IsDirected M) (R : M.Chain) {j : ℕ} (hj : j < M.len R)
    (h : M.mate (fwd M R j, false) = (fwd M R j, false)) : j = 0 ∧ M.IsPath R := by
  by_contra hc
  have key : ∃ i < M.len R, M.mate (fwd M R i, true) = (fwd M R j, false) := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · have hR : ¬M.IsPath R := fun hR => hc ⟨rfl, hR⟩
      refine ⟨M.len R - 1, by omega, ?_⟩
      rcases mate_fwd hM R (show M.len R - 1 < M.len R by omega) with h1 | h1 | h1
      · omega
      · exact h1.2.2
      · exact absurd h1.2.1 hR
    · refine ⟨j - 1, by omega, ?_⟩
      rcases mate_fwd hM R (show j - 1 < M.len R by omega) with h1 | h1 | h1
      · rw [h1.2, Nat.sub_add_cancel h0]
      · omega
      · omega
  obtain ⟨i, -, hi⟩ := key
  have h2 := M.mate_mate (fwd M R i, true)
  rw [hi, h] at h2
  simp at h2

/-- A curve of a chain with an unmatched head is the last one of a path. -/
theorem eq_len_of_mate_eq (hM : IsDirected M) (R : M.Chain) {j : ℕ} (hj : j < M.len R)
    (h : M.mate (fwd M R j, true) = (fwd M R j, true)) : j + 1 = M.len R ∧ M.IsPath R := by
  rcases mate_fwd hM R hj with h1 | h1 | h1
  · rw [h1.2] at h; simp at h
  · rw [h1.2.2] at h; simp at h
  · exact ⟨h1.1, h1.2.1⟩

end FurtherTheorems.SLnInjective
