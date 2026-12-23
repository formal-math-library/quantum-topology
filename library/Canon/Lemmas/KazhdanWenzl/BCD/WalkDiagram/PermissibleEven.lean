/-
The walk rule of the diagrams of an even orthogonal group.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleOdd

/-!
# The diagrams of an even orthogonal group

For even `N = 2 m` and the orthogonal parameters at `q = ±1` or `q` not of finite order the
diagrams with at most `N` boxes in the first two columns are regular. At a self-associate diagram,
with `m` rows and fewer boxes in the second column, the steps to its two associate neighbours,
one box more and one box less at the end of the first column, share the eigenvalue of the content
`-m`; this is the twin point.

* `TubaWenzl.isRegular_permissibleOrthogonal_even`: the regularity for even `N`.
* `TubaWenzl.isRegular_permissibleOrthogonal`: the regularity for every positive `N`.
-/

namespace TubaWenzl

open Finset

variable {k : Type*} [Field k] [CharZero k]

/-- The diagrams of an even orthogonal group are regular for its parameters. -/
theorem isRegular_permissibleOrthogonal_even {N : ℕ} (hN : Even N) (hN0 : 0 < N) {q : kˣ}
    (h : 1 + qInt q (N - 1) ≠ 0) (hq : q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder (q : k)) :
    (Param.orth N q h).IsRegular (permissibleOrthogonal N) := by
  obtain ⟨m, rfl⟩ := hN
  have hconj : ∀ c : ℤ, (Param.orth (m + m) q h).conj ((Param.orth (m + m) q h).content c) =
      (Param.orth (m + m) q h).content (1 - 2 * (m : ℤ) - c) := fun c => by
    rw [(Param.orth (m + m) q h).conj_content_of_family (ε := 1) (one_mul 1)
      (by simp [Param.orth])
      (show 1 + qInt q (m + m - 1) - 1 = 1 * qInt q (m + m - 1) by ring)]
    congr 1
    omega
  have hr : ((Param.orth (m + m) q h).r : k) = (q : k) ^ (m + m - 1) := by simp [Param.orth]
  have heq := (Param.orth (m + m) q h).content_injective (show q = 1 ∨ q = -1 ∨ _ from hq)
  generalize hP : Param.orth (m + m) q h = P at hconj hr heq ⊢
  have hPq : P.q = q := by rw [← hP]; rfl
  have htwin : P.IsTwin (P.content (-(m : ℤ))) := by
    refine Or.inl ⟨?_, ?_, fun e => ?_⟩
    · rw [hconj, ← P.content_add_one]
      congr 1
      ring
    · rw [P.scale_content, hPq, hr, ← pow_succ', ← zpow_natCast (q : k) (_ + 1), ← zpow_neg]
      congr 1
      omega
    · rw [← P.content_add_one, ← P.content_add_one] at e
      have := heq e
      omega
  have htwin' : ∀ {c : ℤ}, P.IsTwin (P.content c) → c = -(m : ℤ) := fun {c} hT => by
    rcases hT with hT | hT
    · have e := hT.conj_eq
      rw [hconj, ← P.content_add_one] at e
      have := heq e
      omega
    · -- a left twin would have the opposite value of `scale`
      have e := hT.scale_eq
      have e' := hT.conj_eq
      rw [Param.transpose_conj, Param.transpose_right, hconj, ← P.content_sub_one] at e'
      obtain rfl : c = 1 - (m : ℤ) := by
        have := heq e'
        omega
      rw [Param.transpose_scale, P.scale_content, Param.transpose_q, Param.transpose_r, hPq, hr,
        ← zpow_natCast (q : k) (m + m - 1), neg_mul, ← zpow_neg_one (q : k),
        ← zpow_add₀ q.ne_zero, inv_neg, ← zpow_neg, show 2 * (1 - (m : ℤ)) =
          -(-1 + ((m + m - 1 : ℕ) : ℤ)) by omega] at e
      exact (zpow_ne_zero _ q.ne_zero (self_eq_neg.1 e)).elim
  have hnode : ∀ μ s, P.node μ s = P.content
      (Sum.elim (fun i => addContent μ i) (fun i => 1 - 2 * (m : ℤ) - remContent μ i) s) :=
    fun μ s => by
      rcases s with i | i
      · rfl
      · exact hconj _
  -- the only pair of corners with contents adding up to `1 - N`
  have hpair : ∀ μ ∈ permissibleOrthogonal (m + m), ∀ i ∈ addRows μ, ∀ j ∈ remRows μ,
      addContent μ i = 1 - 2 * (m : ℤ) - remContent μ j →
        addContent μ i = -(m : ℤ) ∧ μ.colLen 1 < m := by
    intro μ hμ i hi j hj
    have hsum : μ.colLen 0 + μ.colLen 1 ≤ m + m := hμ
    have := addRow_cases hi
    have := removeRow_cases hj
    have := μ.colLen_anti 0 1 (Nat.zero_le 1)
    have h0 := rowLen_le_iff (μ := μ) (i := j) (j := 1)
    simp only [addContent, remContent]
    omega
  refine
    { bot_mem := ?_
      lower := fun μ hμ ν hν =>
        (Nat.add_le_add (colLen_mono hν 0) (colLen_mono hν 1)).trans hμ
      node_eq := ?_
      twin := ?_
      gain_eq_zero := ?_
      self_or_apart := ?_
      content_eq := fun μ _ x _ y _ e _ h => heq h }
  · show YoungDiagram.colLen ⊥ 0 + YoungDiagram.colLen ⊥ 1 ≤ m + m
    rw [YoungDiagram.colLen_bot, YoungDiagram.colLen_bot]
    exact Nat.zero_le _
  · intro μ hμ s hs t ht e
    rw [hnode, hnode] at e
    have e' := heq e
    rw [hnode μ s]
    rcases s with i | i <;> rcases t with j | j <;>
      simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs ht <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · exact Or.inl (congrArg _ (addContent_injective μ e'))
    · refine Or.inr ⟨?_, by simp⟩
      rw [Sum.elim_inl, (hpair μ hμ i hs j ht e'.symm).1]
      exact htwin
    · refine Or.inr ⟨?_, by simp⟩
      rw [Sum.elim_inr, ← e', (hpair μ hμ j ht i hs e').1]
      exact htwin
    · exact Or.inl (congrArg _ (remContent_injective μ (by omega)))
  · intro μ hμ s hs hS hT hsimple
    rw [hnode] at hT
    have hc := htwin' hT
    have hsum : μ.colLen 0 + μ.colLen 1 ≤ m + m := hμ
    have hAB := μ.colLen_anti 0 1 (Nat.zero_le 1)
    -- the diagram is self-associate
    obtain ⟨hm, hlt⟩ : μ.colLen 0 = m ∧ μ.colLen 1 < m := by
      rcases s with i | i <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hc
      · have hS' : (addRow μ i).colLen 0 + (addRow μ i).colLen 1 ≤ m + m := hS
        rw [colLen_addRow hs, colLen_addRow hs] at hS'
        have := addRow_cases hs
        simp only [addContent] at hc
        split_ifs at hS' <;> omega
      · have := removeRow_cases hs
        have h0 := rowLen_le_iff (μ := μ) (i := i) (j := 1)
        simp only [remContent] at hc
        omega
    have h0 := rowLen_le_iff (μ := μ) (i := m) (j := 0)
    have h1 := rowLen_le_iff (μ := μ) (i := m - 1) (j := 0)
    have h2 := rowLen_le_iff (μ := μ) (i := m - 1) (j := 1)
    have hadd : Sum.inl m ∈ steps μ := Param.inl_mem_steps.2 (mem_addRows.2 (by omega))
    have hrem : Sum.inr (m - 1) ∈ steps μ := Param.inr_mem_steps.2 (mem_remRows.2 (by
      have : m - 1 + 1 = m := by omega
      rw [this]
      omega))
    have e1 : P.node μ (Sum.inl m) = P.node μ s := by
      rw [hnode, hnode μ s, hc]
      congr 1
      simp only [Sum.elim_inl, addContent]
      omega
    have e2 : P.node μ (Sum.inr (m - 1)) = P.node μ s := by
      rw [hnode, hnode μ s, hc]
      congr 1
      simp only [Sum.elim_inr, remContent]
      omega
    exact Sum.inl_ne_inr ((hsimple _ hadd e1).trans (hsimple _ hrem e2).symm)
  · intro μ hμ i hi hout
    have hout' : ¬(addRow μ i).colLen 0 + (addRow μ i).colLen 1 ≤ m + m := hout
    rw [colLen_addRow hi, colLen_addRow hi] at hout'
    have hcases := addRow_cases hi
    have hAB := μ.colLen_anti 0 1 (Nat.zero_le 1)
    have hsum' : μ.colLen 0 + μ.colLen 1 ≤ m + m := hμ
    obtain ⟨hsum, hcol⟩ : μ.colLen 0 + μ.colLen 1 = m + m ∧
        (μ.rowLen i = 0 ∧ i = μ.colLen 0 ∨ μ.rowLen i = 1 ∧ i = μ.colLen 1) := by
      split_ifs at hout' <;> omega
    rcases hAB.eq_or_lt with he | hlt
    · -- two full columns of height `m`
      have hc : addContent μ i = -(m : ℤ) := by
        have := rowLen_le_iff (μ := μ) (i := i) (j := 0)
        simp only [addContent]
        omega
      have hn : P.node μ (Sum.inl i) = P.content (-(m : ℤ)) := by
        rw [hnode, Sum.elim_inl, hc]
      refine Param.stepGain_eq_zero_of_num (fun t ht e => ?_) (by rw [hn]; exact htwin.num_eq_zero)
      rw [hnode, hnode μ (Sum.inl i)] at e
      have e' := heq e
      rcases t with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at ht <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at e'
      · exact congrArg _ (addContent_injective μ e')
      · have := (hpair μ hμ i hi j ht e'.symm).2
        omega
    have hB : μ.colLen 1 ∈ addRows μ ∧ μ.rowLen (μ.colLen 1) = 1 := by
      have h1 := rowLen_le_iff (μ := μ) (i := μ.colLen 1) (j := 1)
      have h0 := rowLen_le_iff (μ := μ) (i := μ.colLen 1) (j := 0)
      have h1' := rowLen_le_iff (μ := μ) (i := μ.colLen 1 - 1) (j := 1)
      rw [mem_addRows]
      omega
    have hA : μ.colLen 0 ∈ addRows μ ∧ μ.rowLen (μ.colLen 0) = 0 := by
      have h0 := rowLen_le_iff (μ := μ) (i := μ.colLen 0) (j := 0)
      have h0' := rowLen_le_iff (μ := μ) (i := μ.colLen 0 - 1) (j := 0)
      rw [mem_addRows]
      omega
    obtain ⟨j, hj, hji, hne⟩ : ∃ j ∈ addRows μ,
        addContent μ j + addContent μ i = 1 - 2 * (m : ℤ) ∧ addContent μ j ≠ addContent μ i := by
      simp only [addContent]
      rcases hcol with ⟨hl, he⟩ | ⟨hl, he⟩
      · exact ⟨_, hB.1, by rw [hl, hB.2]; push_cast; omega⟩
      · exact ⟨_, hA.1, by rw [hl, hA.2]; push_cast; omega⟩
    refine Param.stepGain_eq_zero_of_conj (Param.inl_mem_steps.2 hj) (fun e => hne (heq e)) ?_
    show P.conj (P.content _) = P.content _
    rw [hconj]
    congr 1
    omega
  · intro μ hμ i hi hν
    refine Or.inr ?_
    have hcases := addRow_cases hi
    have hAB := μ.colLen_anti 0 1 (Nat.zero_le 1)
    have hAB' := (addRow μ i).colLen_anti 0 1 (Nat.zero_le 1)
    have hsum : μ.colLen 0 + μ.colLen 1 ≤ m + m := hμ
    have hsum' : (addRow μ i).colLen 0 + (addRow μ i).colLen 1 ≤ m + m := hν
    by_cases hout : addContent μ i = -(m : ℤ)
    · refine Or.inr (Or.inl ⟨by rw [hout]; exact htwin, fun s hs e => ?_⟩)
      rw [hnode] at e
      have e' := heq e
      have hA : (addRow μ i).colLen 0 = m + 1 := by
        rw [colLen_addRow hi, colLen_addRow hi] at hsum'
        rw [colLen_addRow hi]
        simp only [addContent] at hout
        split_ifs at hsum' ⊢ <;> omega
      rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at e'
      · have := addRow_cases hs
        simp only [addContent] at e' hout
        omega
      · have := removeRow_cases hs
        have := rowLen_le_iff (μ := addRow μ i) (i := j) (j := 1)
        simp only [addContent, remContent] at e' hout
        omega
    rw [colLen_addRow hi, colLen_addRow hi] at hsum'
    rw [hconj]
    by_cases hin : addContent μ i = 1 - (m : ℤ)
    · refine Or.inr (Or.inr ⟨by rw [hin, show 1 - 2 * (m : ℤ) - (1 - m) = -m by ring]; exact htwin,
        fun s hs e => ?_⟩)
      rw [hnode] at e
      have e' := heq e
      have hA : μ.colLen 0 + 1 = m := by
        simp only [addContent] at hin
        split_ifs at hsum' <;> omega
      rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at e'
      · have := addRow_cases hs
        simp only [addContent] at e' hin
        omega
      · have := removeRow_cases hs
        simp only [addContent, remContent] at e' hin
        omega
    refine Or.inl ⟨fun s hs e => ?_, ?_, ?_⟩
    · rw [hnode] at e
      have he := heq e
      rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at he
      · have := addRow_cases hs
        have h5 : i = j → addContent μ j = addContent μ i := fun e => by rw [e]
        simp only [addContent] at hout hin he h5
        split_ifs at hsum' <;> omega
      · exact addContent_ne_remContent hi hs (by omega)
    · rw [← P.content_add_one]
      exact fun e => hout (by have := heq e; omega)
    · rw [← P.content_sub_one]
      exact fun e => hin (by have := heq e; omega)

/-- The diagrams of an orthogonal group are regular for its parameters. -/
theorem isRegular_permissibleOrthogonal {N : ℕ} (hN : 0 < N) {q : kˣ}
    (h : 1 + qInt q (N - 1) ≠ 0) (hq : q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder (q : k)) :
    (Param.orth N q h).IsRegular (permissibleOrthogonal N) :=
  (Nat.even_or_odd N).elim (fun e => isRegular_permissibleOrthogonal_even e hN h hq)
    fun o => isRegular_permissibleOrthogonal_odd o h hq

end TubaWenzl
