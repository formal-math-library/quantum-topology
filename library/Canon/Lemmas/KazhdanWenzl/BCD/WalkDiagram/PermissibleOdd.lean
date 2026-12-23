/-
The walk rule of the diagrams of an odd orthogonal group.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.OrthoSymplectic
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleSymplectic

/-!
# The diagrams of an odd orthogonal group

For odd `N` and the orthogonal parameters at `q = ±1` or `q` not of finite order the diagrams
with at most `N` boxes in the first two columns are regular: two corners with contents adding up
to `1 - N` are the boxes below the first two columns when these are full, and there the gains
vanish.

* `TubaWenzl.isRegular_permissibleOrthogonal_odd`: the regularity.
-/

namespace TubaWenzl

open Finset

variable {k : Type*} [Field k] [CharZero k]

/-- The diagrams of an odd orthogonal group are regular for its parameters. -/
theorem isRegular_permissibleOrthogonal_odd {N : ℕ} (hN : Odd N) {q : kˣ}
    (h : 1 + qInt q (N - 1) ≠ 0) (hq : q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder (q : k)) :
    (Param.orth N q h).IsRegular (permissibleOrthogonal N) := by
  have hconj : ∀ c : ℤ, (Param.orth N q h).conj ((Param.orth N q h).content c) =
      (Param.orth N q h).content (-((N - 1 : ℕ) : ℤ) - c) :=
    (Param.orth N q h).conj_content_of_family (ε := 1) (one_mul 1)
      (by simp [Param.orth]) (show 1 + qInt q (N - 1) - 1 = 1 * qInt q (N - 1) by ring)
  have heq := (Param.orth N q h).content_injective (show q = 1 ∨ q = -1 ∨ _ from hq)
  generalize Param.orth N q h = P at hconj heq ⊢
  obtain ⟨t, rfl⟩ := hN
  have hconj' : ∀ c : ℤ, P.conj (P.content c) = P.content (-(2 * (t : ℤ)) - c) := fun c => by
    rw [hconj]
    congr 2
  have hnode : ∀ μ s, P.node μ s = P.content
      (Sum.elim (fun i => addContent μ i) (fun i => -(2 * (t : ℤ)) - remContent μ i) s) :=
    fun μ s => by
      rcases s with i | i
      · rfl
      · exact hconj' _
  have hpair : ∀ μ ∈ permissibleOrthogonal (2 * t + 1), ∀ i ∈ addRows μ, ∀ j ∈ remRows μ,
      addContent μ i ≠ -(2 * (t : ℤ)) - remContent μ j := by
    intro μ hμ i hi j hj
    have hsum : μ.colLen 0 + μ.colLen 1 ≤ 2 * t + 1 := hμ
    have := addRow_cases hi
    have := removeRow_cases hj
    have := μ.colLen_anti 0 1 (Nat.zero_le 1)
    simp only [addContent, remContent]
    omega
  have hinj : ∀ μ ∈ permissibleOrthogonal (2 * t + 1), Set.InjOn (P.node μ) (steps μ) := by
    intro μ hμ s hs u hu e
    rw [hnode, hnode] at e
    have e' := heq e
    rcases s with i | i <;> rcases u with j | j <;>
      simp only [mem_coe, steps, inl_mem_disjSum, inr_mem_disjSum] at hs hu <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · exact congrArg _ (addContent_injective μ e')
    · exact absurd e' (hpair μ hμ i hs j hu)
    · exact absurd e'.symm (hpair μ hμ j hu i hs)
    · exact congrArg _ (remContent_injective μ (by omega))
  refine Param.IsRegular.of_injOn ?_ ?_ ?_ ?_ ?_ ?_
  · show YoungDiagram.colLen ⊥ 0 + YoungDiagram.colLen ⊥ 1 ≤ 2 * t + 1
    rw [YoungDiagram.colLen_bot, YoungDiagram.colLen_bot]
    exact Nat.zero_le _
  · exact fun μ hμ ν hν => (Nat.add_le_add (colLen_mono hν 0) (colLen_mono hν 1)).trans hμ
  · exact hinj
  · intro μ hμ i hi hout
    have hout' : ¬(addRow μ i).colLen 0 + (addRow μ i).colLen 1 ≤ 2 * t + 1 := hout
    rw [colLen_addRow hi, colLen_addRow hi] at hout'
    have hcases := addRow_cases hi
    have hAB := μ.colLen_anti 0 1 (Nat.zero_le 1)
    have hsum' : μ.colLen 0 + μ.colLen 1 ≤ 2 * t + 1 := hμ
    obtain ⟨hsum, hcol⟩ : μ.colLen 0 + μ.colLen 1 = 2 * t + 1 ∧
        (μ.rowLen i = 0 ∧ i = μ.colLen 0 ∨ μ.rowLen i = 1 ∧ i = μ.colLen 1) := by
      split_ifs at hout' <;> omega
    have hlt : μ.colLen 1 < μ.colLen 0 := by omega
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
        addContent μ j + addContent μ i = -(2 * (t : ℤ)) ∧ addContent μ j ≠ addContent μ i := by
      simp only [addContent]
      rcases hcol with ⟨hl, he⟩ | ⟨hl, he⟩
      · exact ⟨_, hB.1, by rw [hl, hB.2]; push_cast; omega⟩
      · exact ⟨_, hA.1, by rw [hl, hA.2]; push_cast; omega⟩
    refine Param.stepGain_eq_zero_of_conj (Param.inl_mem_steps.2 hj) (fun e => hne (heq e)) ?_
    show P.conj (P.content _) = P.content _
    rw [hconj']
    congr 1
    omega
  · intro μ hμ i hi hν
    by_cases hself : 2 * addContent μ i = -(2 * (t : ℤ))
    · left
      rw [hconj']
      congr 1
      omega
    rw [hconj', ← P.content_add_one, ← P.content_sub_one]
    refine Or.inr ⟨fun s hs e => ?_, fun e => by have := heq e; omega,
      fun e => by have := heq e; omega⟩
    rw [hnode] at e
    have he := heq e
    rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at he
    · have h1 := addRow_cases hi
      have h2 := addRow_cases hs
      have h3 := μ.colLen_anti 0 1 (Nat.zero_le 1)
      have h4 : (addRow μ i).colLen 0 + (addRow μ i).colLen 1 ≤ 2 * t + 1 := hν
      rw [colLen_addRow hi, colLen_addRow hi] at h4
      have h5 : i = j → addContent μ j = addContent μ i := fun e => by rw [e]
      simp only [addContent] at hself he h5
      split_ifs at h4 <;> omega
    · exact addContent_ne_remContent hi hs (by omega)
  · exact fun μ _ x _ y _ e _ h => heq h

end TubaWenzl
