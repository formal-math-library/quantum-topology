/-
The steps that count at the diagrams of an orthogonal fusion label set.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.OrthogonalNodes

/-!
# The effective steps in an orthogonal fusion label set

At the diagrams of `orthogonalLabels N M` with equal nodes outside the twin points two of the
steps, with conjugate nodes, cancel in the ratio of numerator and denominator. Without them the
nodes are separated, and the gains of the steps that leave the set vanish, except at the hook
`[M - 1, 1 ^ (N - 2)]`: there the nodes that remain are those of the diagram `[1]`, and one step
leaves the set with gain `d⁻¹`.

* `TubaWenzl.Param.gain_erase_pair`, `TubaWenzl.Param.ratio_erase_pair`: a pair of conjugate
  nodes cancels.
* `TubaWenzl.stepGain_eq_zero_orthogonal`: the gains away from the equal nodes.
* `TubaWenzl.exists_isEffective_orthogonal`, `TubaWenzl.exists_isEffective_hook`: the effective
  steps.
* `TubaWenzl.ratio_hook`, `TubaWenzl.adjacent_hook`: the hook and its neighbours.
-/

namespace TubaWenzl

open Finset Filter YoungDiagram

namespace Param

variable {k : Type*} [Field k] {P : Param k} {ι : Type*} [DecidableEq ι] {s : Finset ι}
  {v : ι → k} {p t : ι}

/-- Without two conjugate nodes a balanced family is balanced. -/
theorem IsBalanced.erase_pair {m : ℕ} (hX : P.IsBalanced s v m) (hp : p ∈ s) (ht : t ∈ s)
    (hpt : p ≠ t) (h : P.conj (v p) = v t) :
    P.IsBalanced ((s.erase p).erase t) v (m - 1) := by
  have ht' : t ∈ s.erase p := mem_erase.2 ⟨hpt.symm, ht⟩
  have hc : 2 ≤ 2 * m + 1 := by
    rw [← hX.card]
    exact one_lt_card.2 ⟨p, hp, t, ht, hpt⟩
  have hm : m - 1 + 1 = m := by omega
  refine ⟨fun i hi => hX.scale_ne i (mem_of_mem_erase (mem_of_mem_erase hi)), ?_, ?_, fun hη => ?_⟩
  · rw [card_erase_of_mem ht', card_erase_of_mem hp, hX.card]
    omega
  · have e := hX.prod_scale
    rw [← mul_prod_erase s _ hp, ← mul_prod_erase _ _ ht', ← mul_assoc, ← h,
      P.scale_conj (hX.scale_ne p hp), mul_div_cancel₀ _ (hX.scale_ne p hp), ← hm,
      pow_succ' (((P.r : k)⁻¹) ^ 2) (m - 1)] at e
    exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero P.r.ne_zero)) e
  · have e := hX.sum hη
    rw [← add_sum_erase s _ hp, ← add_sum_erase _ _ ht', ← h] at e
    have ec : P.conj (v p) = -v p - (P.r : k)⁻¹ * (P.d - 1) := by
      simp only [conj, hη, zero_mul, add_zero, div_one]
      ring
    rw [ec, ← hm, Nat.cast_succ] at e
    linear_combination e

/-- Two conjugate nodes cancel in the ratio. -/
theorem ratio_erase_pair (hv : P.scale (v p) ≠ 0) (hp : p ∈ s) (ht : t ∈ s) (hpt : p ≠ t)
    (h : P.conj (v p) = v t) :
    ∀ᶠ u : k in cofinite, P.ratio ((s.erase p).erase t) v u = P.ratio s v u := by
  filter_upwards [eventually_cofinite_ne (v p), eventually_cofinite_ne (v t)] with u hu hu'
  have h' : P.conj (v t) = v p := by rw [← h, P.conj_conj hv]
  have := sub_ne_zero.2 hu
  have := sub_ne_zero.2 hu'
  rw [ratio, ratio, ← mul_prod_erase s _ hp, ← mul_prod_erase _ _ (mem_erase.2 ⟨hpt.symm, ht⟩),
    h, h']
  field_simp

/-- Two conjugate nodes cancel in the gain of a step with another node. -/
theorem gain_erase_pair (hv : P.scale (v p) ≠ 0) (hp : p ∈ s) (ht : t ∈ s) (hpt : p ≠ t)
    (h : P.conj (v p) = v t) {i : ι} (h1 : v i ≠ v p) (h2 : v i ≠ v t) :
    P.gain ((s.erase p).erase t) v i = P.gain s v i := by
  classical
  have h' : P.conj (v t) = v p := by rw [← h, P.conj_conj hv]
  have hiff : IsSimple ((s.erase p).erase t) v i ↔ IsSimple s v i :=
    ⟨fun H j hj e => H j (mem_erase.2 ⟨fun ej => h2 (ej ▸ e.symm),
      mem_erase.2 ⟨fun ej => h1 (ej ▸ e.symm), hj⟩⟩) e,
    fun H j hj e => H j (mem_of_mem_erase (mem_of_mem_erase hj)) e⟩
  have hf : ((s.erase p).erase t).filter (fun j => v j ≠ v i) =
      ((s.filter fun j => v j ≠ v i).erase p).erase t := by
    rw [filter_erase, filter_erase]
  rw [gain, gain]
  simp only [hiff]
  congr 1
  rw [hf, ← mul_prod_erase _ _ (mem_filter.2 ⟨hp, h1.symm⟩),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨hpt.symm, mem_filter.2 ⟨ht, h2.symm⟩⟩), h, h']
  have := sub_ne_zero.2 h1
  have := sub_ne_zero.2 h2
  field_simp

end Param

variable {N M i : ℕ} {μ : YoungDiagram}

/-- The steps that leave an orthogonal label set. -/
theorem addRow_notMem_cases (hμ : μ ∈ orthogonalLabels N M) (hi : i ∈ addRows μ)
    (hout : addRow μ i ∉ orthogonalLabels N M) :
    (μ.colLen 0 + μ.colLen 1 = N ∧ (μ.rowLen i = 0 ∨ μ.rowLen i = 1)) ∨
      (μ.rowLen 0 + μ.rowLen 1 = M ∧ i ≤ 1) := by
  rw [mem_orthogonalLabels_iff] at hμ
  rw [mem_orthogonalLabels_iff, colLen_addRow hi, colLen_addRow hi, rowLen_addRow hi,
    rowLen_addRow hi] at hout
  have := addRow_cases hi
  split_ifs at hout <;> (try subst i) <;> omega

/-- Where boxes can be added where the first row and the first column are as long as possible. -/
theorem addRows_of_extreme (hN : 3 ≤ N) (hM : 3 ≤ M) (hμ : μ ∈ orthogonalLabels N M)
    (h : μ.rowLen 0 + μ.colLen 0 = N + M - 2) (hi : i ∈ addRows μ) :
    (i = 0 ∨ i = μ.colLen 0 ∨ (i = 1 ∧ μ.rowLen 0 = M - 1 ∧ μ.colLen 0 = N - 1)) ∧
      addRow μ i ∉ orthogonalLabels N M := by
  have hi' := mem_addRows.1 hi
  have hcases := rowLen_add_colLen_eq_cases hN hM hμ h
  have := μ.rowLen_anti 0 1 (Nat.zero_le 1)
  have hb : μ.rowLen 1 ≤ 1 := by omega
  have hwhere : i = 0 ∨ i = μ.colLen 0 ∨
      (i = 1 ∧ μ.rowLen 0 = M - 1 ∧ μ.colLen 0 = N - 1) := by
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with e | e | e
    · exact Or.inl e
    · subst e
      have h0 := rowLen_le_iff (μ := μ) (i := 1) (j := 0)
      simp only [one_ne_zero, false_or, Nat.sub_self] at hi'
      omega
    · have h1 := μ.rowLen_anti 1 (i - 1) (by omega)
      have h0 : μ.colLen 0 ≤ i := rowLen_eq_zero_iff.1 (by omega)
      have h2 := (mem_range.1 (mem_filter.1 hi).1)
      omega
  refine ⟨hwhere, ?_⟩
  rw [mem_orthogonalLabels_iff, colLen_addRow hi, colLen_addRow hi, rowLen_addRow hi,
    rowLen_addRow hi]
  have hA : μ.rowLen (μ.colLen 0) = 0 := rowLen_eq_zero_iff.2 le_rfl
  rcases hwhere with rfl | rfl | ⟨rfl, ha, hA'⟩ <;> split_ifs <;> omega

/-- The lengths of the hook `[M - 1, 1 ^ (N - 2)]`. -/
theorem lengths_hook (hN : 3 ≤ N) (hM : 3 ≤ M) :
    (hookShape (M - 2) (N - 2)).rowLen 0 = M - 1 ∧
      (hookShape (M - 2) (N - 2)).colLen 0 = N - 1 ∧
      (hookShape (M - 2) (N - 2)).rowLen 1 = 1 ∧
      (hookShape (M - 2) (N - 2)).colLen 1 = 1 := by
  rw [rowLen_zero_hookShape, colLen_zero_hookShape, rowLen_one_hookShape, colLen_one_hookShape]
  omega

/-- Below its first row the hook has rows of one box, `N - 2` of them. -/
theorem rowLen_hook (hN : 3 ≤ N) (i : ℕ) (hi : i ≠ 0) :
    (hookShape (M - 2) (N - 2)).rowLen i = if i < N - 1 then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_hookShape]
  split_ifs <;> omega

/-- The hook `[M - 1, 1 ^ (N - 2)]` is an orthogonal label. -/
theorem hook_mem_orthogonalLabels (hN : 3 ≤ N) (hM : 3 ≤ M) :
    hookShape (M - 2) (N - 2) ∈ orthogonalLabels N M := by
  rw [hookShape_mem_orthogonalLabels]
  omega

/-- A diagram of the set with the first row and column of the hook is the hook. -/
theorem eq_hookShape_of_lengths (hN : 3 ≤ N) (hM : 3 ≤ M) (hμ : μ ∈ orthogonalLabels N M)
    (ha : μ.rowLen 0 = M - 1) (hA : μ.colLen 0 = N - 1) : μ = hookShape (M - 2) (N - 2) := by
  obtain ⟨hc, hr⟩ := hμ
  refine ext_rowLen fun i => ?_
  rcases i.eq_zero_or_pos with rfl | hi
  · rw [rowLen_zero_hookShape]
    omega
  · rw [rowLen_hook hN i (by omega)]
    have := μ.rowLen_anti 1 i hi
    have h0 := rowLen_le_iff (μ := μ) (i := i) (j := 0)
    split_ifs <;> omega

/-- Smaller diagrams of an orthogonal label set are in it. -/
theorem removeRow_mem_orthogonalLabels (hμ : μ ∈ orthogonalLabels N M) (hi : i ∈ remRows μ) :
    removeRow μ i ∈ orthogonalLabels N M :=
  ⟨(Nat.add_le_add (colLen_mono (removeRow_le hi) 0) (colLen_mono (removeRow_le hi) 1)).trans
    hμ.1, (Nat.add_le_add (rowLen_mono (removeRow_le hi) 0)
      (rowLen_mono (removeRow_le hi) 1)).trans hμ.2⟩

section Nodes

variable {k : Type*} [Field k] {P : Param k}
  (hN : 3 ≤ N) (hM : 3 ≤ M) (hq : IsPrimitiveRoot ((P.q : k) ^ 2) (N + M - 2))
  (hr : (P.r : k) = (P.q : k) ^ (N - 1))
include hN hM hq hr

/-- Away from the diagrams with the longest first row and column the nodes are separated. -/
theorem isSeparated_node_orthogonal (hs : Even M → (P.q : k) ^ (N + M - 2) = -1)
    (hμ : μ ∈ orthogonalLabels N M) (hne : μ.rowLen 0 + μ.colLen 0 ≠ N + M - 2) :
    P.IsSeparated (steps μ) (P.node μ) := by
  intro s hs' t ht e
  rcases node_orthogonal_eq_cases hN hM hq hr hμ hs' ht e with
    h | ⟨h1, h2, hp⟩ | ⟨h1, h2, hp⟩ | ⟨h1, -⟩
  · exact Or.inl h
  · obtain ⟨-, -, e1, e2⟩ := mem_steps_colPair hN hM hq hr h1 h2
    refine Or.inr ⟨Or.inl ?_, fun l hl el => ?_⟩
    · have he : P.node μ s = P.content (-(μ.colLen 0 : ℤ)) := by
        rcases Sym2.eq_iff.1 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [e1, e2]
      rw [he]
      exact isRightTwin_content_neg hN hM hq hr h1
    · rcases node_orthogonal_eq_cases hN hM hq hr hμ hs' hl el with
        h | ⟨-, -, hp'⟩ | ⟨-, -, hp'⟩ | ⟨h', -⟩
      · exact Or.inl h
      · exact Or.inr (Sym2.congr_right.1 (hp'.trans hp.symm))
      · rw [Sym2.eq_iff] at hp hp'
        rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hp' with ⟨hp', -⟩ | ⟨hp', -⟩ <;>
          simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hp' <;> omega
      · exact absurd h' hne
  · obtain ⟨-, -, e1, e2⟩ := mem_steps_rowPair hN hM hq hr h1 h2
    refine Or.inr ⟨Or.inr ?_, fun l hl el => ?_⟩
    · have he : P.node μ s = P.content (μ.rowLen 0 : ℤ) := by
        rcases Sym2.eq_iff.1 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [e1, e2]
      rw [he]
      exact isRightTwin_transpose_content hN hM hq hr h1 (hs ⟨μ.rowLen 0, by omega⟩)
    · rcases node_orthogonal_eq_cases hN hM hq hr hμ hs' hl el with
        h | ⟨h', h'', hp'⟩ | ⟨-, -, hp'⟩ | ⟨h', -⟩
      · exact Or.inl h
      · rw [Sym2.eq_iff] at hp hp'
        rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hp' with ⟨hp', -⟩ | ⟨hp', -⟩ <;>
          simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hp' <;> omega
      · exact Or.inr (Sym2.congr_right.1 (hp'.trans hp.symm))
      · exact absurd h' hne
  · exact absurd h1 hne

/-- A step out of the set with a node of its own, where the numerator vanishes. -/
theorem stepGain_eq_zero_of_isTwin (hμ : μ ∈ orthogonalLabels N M) (hi : i ∈ addRows μ)
    (hne : μ.rowLen 0 + μ.colLen 0 ≠ N + M - 2)
    (hT : P.IsTwin (P.node μ (Sum.inl i)))
    (hcol : μ.colLen 1 < μ.colLen 0 → i ≠ μ.colLen 0)
    (hrow : μ.rowLen 1 < μ.rowLen 0 → i ≠ 0) :
    P.stepGain μ (Sum.inl i) = 0 := by
  refine Param.stepGain_eq_zero_of_num (fun t ht e => ?_) hT.num_eq_zero
  rcases node_orthogonal_eq_cases hN hM hq hr hμ (Param.inl_mem_steps.2 hi) ht e with
    h | ⟨-, h2, hp⟩ | ⟨-, h2, hp⟩ | ⟨h1, -⟩
  · exact h
  · rcases Sym2.eq_iff.1 hp with ⟨hp, -⟩ | ⟨hp, -⟩
    · exact absurd (Sum.inl.inj hp) (hcol h2)
    · simp at hp
  · rcases Sym2.eq_iff.1 hp with ⟨hp, -⟩ | ⟨hp, -⟩
    · exact absurd (Sum.inl.inj hp) (hrow h2)
    · simp at hp
  · exact absurd h1 hne

/-- A step out of the set with a sibling at the conjugate node. -/
theorem stepGain_eq_zero_of_sibling (hμ : μ ∈ orthogonalLabels N M) (hi : i ∈ addRows μ)
    (hne : μ.rowLen 0 + μ.colLen 0 ≠ N + M - 2) {j : ℕ} (hj : j ∈ addRows μ) (hij : j ≠ i)
    (h : ((N + M - 2 : ℕ) : ℤ) ∣ 1 - (N : ℤ) - addContent μ j - addContent μ i) :
    P.stepGain μ (Sum.inl i) = 0 := by
  refine Param.stepGain_eq_zero_of_conj (Param.inl_mem_steps.2 hj) (fun e => ?_) ?_
  · rcases node_orthogonal_eq_cases hN hM hq hr hμ (Param.inl_mem_steps.2 hi)
      (Param.inl_mem_steps.2 hj) e with h | ⟨-, -, hp⟩ | ⟨-, -, hp⟩ | ⟨h1, -⟩
    · exact hij (Sum.inl.inj h)
    · simp at hp
    · simp at hp
    · exact hne h1
  · show P.conj (P.content _) = P.content _
    rw [conj_content_orthogonal hN hM hq hr, Param.content_eq_content_iff (by omega) hq]
    exact h

/-- **Away from the diagrams with equal nodes outside the twin points the gains of the steps
that leave the set vanish.** -/
theorem stepGain_eq_zero_orthogonal (hs : Even M → (P.q : k) ^ (N + M - 2) = -1)
    (hμ : μ ∈ orthogonalLabels N M) (hne : μ.rowLen 0 + μ.colLen 0 ≠ N + M - 2)
    (hi : i ∈ addRows μ) (hout : addRow μ i ∉ orthogonalLabels N M) :
    P.stepGain μ (Sum.inl i) = 0 := by
  have hcases := addRow_notMem_cases hμ hi hout
  have hAB := μ.colLen_anti 0 1 (Nat.zero_le 1)
  have hab := μ.rowLen_anti 0 1 (Nat.zero_le 1)
  rw [mem_orthogonalLabels_iff] at hμ
  rcases hcases with ⟨hsum, hcol⟩ | ⟨hsum, hi1⟩
  · have hc := addRow_cases hi
    rcases hAB.eq_or_lt with he | hlt
    · -- two full columns of the same height
      have hiA : i = μ.colLen 0 := by omega
      subst hiA
      have hn : P.node μ (Sum.inl (μ.colLen 0)) = P.content (-(μ.colLen 0 : ℤ)) :=
        congrArg P.content (addContent_colLen μ)
      refine stepGain_eq_zero_of_isTwin hN hM hq hr hμ hi hne ?_ (fun h => by omega)
        fun _ => by omega
      rw [hn]
      exact Or.inl (isRightTwin_content_neg hN hM hq hr (by omega))
    · have hB : μ.colLen 1 ∈ addRows μ ∧ μ.rowLen (μ.colLen 1) = 1 := by
        have h1 := rowLen_le_iff (μ := μ) (i := μ.colLen 1) (j := 1)
        have h0 := rowLen_le_iff (μ := μ) (i := μ.colLen 1) (j := 0)
        have h1' := rowLen_le_iff (μ := μ) (i := μ.colLen 1 - 1) (j := 1)
        rw [mem_addRows]
        omega
      have hA : μ.rowLen (μ.colLen 0) = 0 := rowLen_eq_zero_iff.2 le_rfl
      rcases hcol with h0 | h1
      · refine stepGain_eq_zero_of_sibling hN hM hq hr hμ hi hne hB.1 (by omega) ⟨0, ?_⟩
        simp only [addContent, hB.2, h0]
        omega
      · refine stepGain_eq_zero_of_sibling hN hM hq hr hμ hi hne (colLen_mem_addRows μ)
          (fun e => by rw [← e] at h1; omega) ⟨0, ?_⟩
        simp only [addContent, h1, hA]
        omega
  · rcases hab.eq_or_lt with he | hlt
    · -- two full rows of the same length
      have hi0 : i = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi1 with h | h
        · exact h
        · subst h
          have := mem_addRows.1 hi
          simp only [one_ne_zero, false_or, Nat.sub_self] at this
          omega
      subst hi0
      have hM2 : M = 2 * μ.rowLen 0 := by omega
      have hn : P.node μ (Sum.inl 0) = P.content (μ.rowLen 0 : ℤ) :=
        congrArg P.content (addContent_zero μ)
      refine stepGain_eq_zero_of_isTwin hN hM hq hr hμ hi hne ?_ ?_ (fun h => by omega)
      · rw [hn]
        exact Or.inr (isRightTwin_transpose_content hN hM hq hr hM2
          (hs ⟨μ.rowLen 0, by omega⟩))
      · intro _ h
        have := rowLen_eq_zero_iff.2 h.symm.le
        omega
    · have h1 : 1 ∈ addRows μ := mem_addRows.2 (Or.inr hlt)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi1 with rfl | rfl
      · refine stepGain_eq_zero_of_sibling hN hM hq hr hμ hi hne h1 one_ne_zero ⟨-1, ?_⟩
        simp only [addContent]
        omega
      · refine stepGain_eq_zero_of_sibling hN hM hq hr hμ hi hne (zero_mem_addRows μ)
          zero_ne_one ⟨-1, ?_⟩
        simp only [addContent]
        omega

/-- Where the first row and column are as long as possible the node in the first row is the
conjugate of the one in the row named: at the hook the second row, else the row below. -/
theorem conj_node_extreme (hμ : μ ∈ orthogonalLabels N M)
    (h : μ.rowLen 0 + μ.colLen 0 = N + M - 2) {j : ℕ}
    (hj : j = if μ.rowLen 0 = M - 1 ∧ μ.colLen 0 = N - 1 then 1 else μ.colLen 0) :
    j ∈ addRows μ ∧ P.conj (P.node μ (Sum.inl 0)) = P.node μ (Sum.inl j) := by
  have hA : μ.rowLen (μ.colLen 0) = 0 := rowLen_eq_zero_iff.2 le_rfl
  show _ ∧ P.conj (P.content (addContent μ 0)) = P.content (addContent μ j)
  rw [conj_content_orthogonal hN hM hq hr, Param.content_eq_content_iff (by omega) hq,
    addContent_zero]
  rcases rowLen_add_colLen_eq_cases hN hM hμ h with
    ⟨h3, ha, hb, h1⟩ | ⟨h3, hA', hB, ha⟩ | ⟨ha, hb, hA', hB⟩
  · rw [if_neg (by omega)] at hj
    subst hj
    exact ⟨colLen_mem_addRows μ, -1, by rw [addContent_colLen]; omega⟩
  · rw [if_neg (by omega)] at hj
    subst hj
    exact ⟨colLen_mem_addRows μ, 0, by rw [addContent_colLen]; omega⟩
  · rw [if_pos ⟨ha, hA'⟩] at hj
    subst hj
    refine ⟨mem_addRows.2 (Or.inr ?_), -1, ?_⟩
    · show μ.rowLen 1 < μ.rowLen 0
      omega
    · simp only [addContent, hb]
      omega

/-- Where the first row and column are as long as possible the nodes other than the one in the
first row are different. -/
theorem injOn_node_extreme (hμ : μ ∈ orthogonalLabels N M)
    (h : μ.rowLen 0 + μ.colLen 0 = N + M - 2) :
    Set.InjOn (P.node μ) ((steps μ).erase (Sum.inl 0) : Finset (ℕ ⊕ ℕ)) := by
  intro s hs t ht e
  simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hs ht
  have hcases := rowLen_add_colLen_eq_cases hN hM hμ h
  rcases node_orthogonal_eq_cases hN hM hq hr hμ hs.1 ht.1 e.symm with
    h | ⟨hA, -, -⟩ | ⟨-, -, hp⟩ | ⟨-, hp⟩
  · exact h.symm
  · omega
  all_goals
    rcases Sym2.eq_iff.1 hp with ⟨hp, -⟩ | ⟨-, hp⟩
    · exact absurd hp hs.2
    · exact absurd hp ht.2

/-- The steps without the two that cancel. -/
theorem isEffective_extreme (hμ : μ ∈ orthogonalLabels N M)
    (h : μ.rowLen 0 + μ.colLen 0 = N + M - 2) {j : ℕ}
    (hj : j = if μ.rowLen 0 = M - 1 ∧ μ.colLen 0 = N - 1 then 1 else μ.colLen 0) :
    P.IsEffective (orthogonalLabels N M) μ
      (((steps μ).erase (Sum.inl 0)).erase (Sum.inl j)) := by
  obtain ⟨hjm, hconj⟩ := conj_node_extreme hN hM hq hr hμ h hj
  have h0 : (Sum.inl 0 : ℕ ⊕ ℕ) ∈ steps μ := Param.inl_mem_steps.2 (zero_mem_addRows μ)
  have hj' : (Sum.inl j : ℕ ⊕ ℕ) ∈ steps μ := Param.inl_mem_steps.2 hjm
  have hA : μ.colLen 0 ≠ 0 := by
    have := rowLen_pos_iff (μ := μ) (i := 0)
    omega
  have hj0 : (Sum.inl 0 : ℕ ⊕ ℕ) ≠ Sum.inl j := fun e => by
    have := Sum.inl.inj e
    split_ifs at hj <;> omega
  have hinj := injOn_node_extreme hN hM hq hr hμ h
  refine
    { subset := (erase_subset _ _).trans (erase_subset _ _)
      balanced := ⟨_, (Param.isBalanced_node μ).erase_pair h0 hj' hj0 hconj⟩
      separated := fun s hs t ht e => Or.inl (hinj (mem_of_mem_erase ht) (mem_of_mem_erase hs) e)
      ratio := Param.ratio_erase_pair (Param.scale_node_ne_zero _) h0 hj' hj0 hconj
      gain_eq := fun s hs ht => ?_ }
  rcases s with i | i
  · exact absurd ht (addRows_of_extreme hN hM hμ h (Param.inl_mem_steps.1 hs)).2
  refine ⟨mem_erase.2 ⟨Sum.inr_ne_inl, mem_erase.2 ⟨Sum.inr_ne_inl, hs⟩⟩, ?_⟩
  refine Param.gain_erase_pair (Param.scale_node_ne_zero _) h0 hj' hj0 hconj (fun e => ?_)
    fun e => ?_
  · rcases node_orthogonal_eq_cases hN hM hq hr hμ h0 hs e with
      h' | ⟨hA', -, -⟩ | ⟨ha', -, -⟩ | ⟨-, hp⟩
    · exact Sum.inr_ne_inl h'
    · have := rowLen_add_colLen_eq_cases hN hM hμ h
      omega
    · have := rowLen_add_colLen_eq_cases hN hM hμ h
      omega
    · simp at hp
  · exact Sum.inr_ne_inl
      (hinj (mem_erase.2 ⟨Sum.inr_ne_inl, hs⟩) (mem_erase.2 ⟨hj0.symm, hj'⟩) e)

/-- **The effective steps away from the hook `[M - 1, 1 ^ (N - 2)]`.** The gains of those that
leave the set vanish. -/
theorem exists_isEffective_orthogonal (hs : Even M → (P.q : k) ^ (N + M - 2) = -1)
    (hμ : μ ∈ orthogonalLabels N M) (hne : μ ≠ hookShape (M - 2) (N - 2)) :
    ∃ T, P.IsEffective (orthogonalLabels N M) μ T ∧
      ∀ s ∈ T, Param.target μ s ∉ orthogonalLabels N M → P.gain T (P.node μ) s = 0 := by
  by_cases h : μ.rowLen 0 + μ.colLen 0 = N + M - 2
  · refine ⟨_, isEffective_extreme hN hM hq hr hμ h rfl, fun s hs' hout => ?_⟩
    rcases s with i | i <;> simp only [mem_erase, ne_eq, Sum.inl.injEq] at hs'
    · exfalso
      obtain ⟨hi, -⟩ := addRows_of_extreme hN hM hμ h (Param.inl_mem_steps.1 hs'.2.2)
      split_ifs at hs' with he
      · exact hne (eq_hookShape_of_lengths hN hM hμ he.1 he.2)
      · omega
    · exact absurd (removeRow_mem_orthogonalLabels hμ (Param.inr_mem_steps.1 hs'.2.2)) hout
  · refine ⟨_, Param.IsEffective.of_isSeparated _ (isSeparated_node_orthogonal hN hM hq hr hs hμ h),
      fun s hs' hout => ?_⟩
    rcases s with i | i
    · exact stepGain_eq_zero_orthogonal hN hM hq hr hs hμ h (Param.inl_mem_steps.1 hs') hout
    · exact absurd (removeRow_mem_orthogonalLabels hμ (Param.inr_mem_steps.1 hs')) hout

/-- The hook `[M - 1, 1 ^ (N - 2)]`: its steps as contents. -/
theorem node_hook :
    ((steps (hookShape (M - 2) (N - 2))).erase (Sum.inl 0)).erase (Sum.inl 1) =
        {Sum.inl (N - 1), Sum.inr 0, Sum.inr (N - 2)} ∧
      P.node (hookShape (M - 2) (N - 2)) (Sum.inl (N - 1)) = P.conj 0 ∧
      P.node (hookShape (M - 2) (N - 2)) (Sum.inr 0) = P.content 1 ∧
      P.node (hookShape (M - 2) (N - 2)) (Sum.inr (N - 2)) = P.content (-1) := by
  obtain ⟨ha, hA, hb, hB⟩ := lengths_hook hN hM
  set e := hookShape (M - 2) (N - 2) with he
  have hrow : ∀ i, i ≠ 0 → e.rowLen i = if i < N - 1 then 1 else 0 := rowLen_hook hN
  have hadd : ∀ i, i ∈ addRows e ↔ i = 0 ∨ i = 1 ∨ i = N - 1 := fun i => by
    rw [mem_addRows]
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h
    · simp
    · simp only [Nat.sub_self, ha, hb, true_or, or_true, iff_true]
      omega
    · rw [hrow i (by omega), hrow (i - 1) (by omega)]
      split_ifs <;> omega
  have hrm : ∀ i, i ∈ remRows e ↔ i = 0 ∨ i = N - 2 := fun i => by
    rw [mem_remRows]
    rcases i.eq_zero_or_pos with rfl | h
    · simp only [zero_add, ha, hb, true_or, iff_true]
      omega
    · rw [hrow i (by omega), hrow (i + 1) (by omega)]
      split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext s
    rcases s with i | i <;>
      (simp only [mem_erase, ne_eq, Sum.inl.injEq, steps, inl_mem_disjSum, inr_mem_disjSum,
        reduceCtorEq, not_false_iff, true_and, mem_insert, mem_singleton, Sum.inr.injEq,
        false_or, or_false, hadd, hrm] <;> omega)
  all_goals
    rw [node_orthogonal hN hM hq hr]
  · rw [← P.content_zero, conj_content_orthogonal hN hM hq hr, Sum.elim_inl]
    congr 1
    rw [show N - 1 = e.colLen 0 from hA.symm, addContent_colLen, hA]
    omega
  · rw [Sum.elim_inr, Param.content_eq_content_iff (by omega) hq]
    refine ⟨-1, ?_⟩
    simp only [remContent, ha]
    omega
  · rw [Sum.elim_inr, Param.content_eq_content_iff (by omega) hq]
    refine ⟨0, ?_⟩
    simp only [remContent, hrow (N - 2) (by omega), if_pos (show N - 2 < N - 1 by omega)]
    omega

/-- The three nodes that remain at the hook and at the diagram `[1]` are the same and different
from each other. -/
theorem node_oneBox :
    steps oneBox = {Sum.inr 0, Sum.inl 0, Sum.inl 1} ∧
      P.node oneBox (Sum.inr 0) = P.conj 0 ∧ P.node oneBox (Sum.inl 0) = P.content 1 ∧
      P.node oneBox (Sum.inl 1) = P.content (-1) ∧
      P.content 1 ≠ P.conj 0 ∧ P.content (-1) ≠ P.conj 0 ∧ P.content 1 ≠ P.content (-1) := by
  have hrow : ∀ i, oneBox.rowLen i = if i = 0 then 1 else 0 := fun i => by
    rw [show oneBox = hookShape 0 0 from hookShape_zero_zero.symm]
    refine eq_of_forall_lt_iff fun j => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_hookShape]
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext s
    rcases s with i | i <;>
      simp only [steps, inl_mem_disjSum, inr_mem_disjSum, mem_addRows, mem_remRows, hrow,
        mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or,
        or_false] <;> split_ifs <;> first | omega | simp_all
  · show P.conj (P.content (remContent oneBox 0)) = _
    rw [show remContent oneBox 0 = 0 by simp [remContent, hrow], P.content_zero]
  · exact congrArg P.content (show addContent oneBox 0 = 1 by simp [addContent, hrow])
  · exact congrArg P.content (show addContent oneBox 1 = -1 by simp [addContent, hrow])
  · rw [← P.content_zero, conj_content_orthogonal hN hM hq hr]
    have key : ∀ {a b : ℤ}, P.content a = P.content b → |a - b| < 2 * (N + M - 2 : ℕ) →
        a = b ∨ a = b + (N + M - 2 : ℕ) ∨ b = a + (N + M - 2 : ℕ) := fun e h =>
      Param.content_eq_cases hq e h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
      have := key e (abs_lt.2 ⟨by omega, by omega⟩) <;> omega

/-- **The effective steps at the hook**: one of them leaves the set, with the gain `d⁻¹` of the
step from `[1]` to the empty diagram. -/
theorem exists_isEffective_hook (hd : P.stepGain oneBox (Sum.inr 0) = P.d⁻¹) :
    ∃ T, P.IsEffective (orthogonalLabels N M) (hookShape (M - 2) (N - 2)) T ∧ ∃ a ∈ T,
      Param.target (hookShape (M - 2) (N - 2)) a ∉ orthogonalLabels N M ∧
      P.node (hookShape (M - 2) (N - 2)) a = P.conj 0 ∧
      P.gain T (P.node (hookShape (M - 2) (N - 2))) a = P.d⁻¹ ∧
      ∀ s ∈ T, Param.target (hookShape (M - 2) (N - 2)) s ∉ orthogonalLabels N M → s = a := by
  obtain ⟨ha, hA, -, -⟩ := lengths_hook hN hM
  have hμ := hook_mem_orthogonalLabels hN hM
  set e := hookShape (M - 2) (N - 2) with he
  have h : e.rowLen 0 + e.colLen 0 = N + M - 2 := by omega
  obtain ⟨hT, ea, e0, e1⟩ := node_hook hN hM hq hr
  obtain ⟨hone, o0, o1, o2, n1, n2, -⟩ := node_oneBox hN hM hq hr
  refine ⟨_, isEffective_extreme hN hM hq hr hμ h (j := 1) (by rw [if_pos ⟨ha, hA⟩]), ?_⟩
  rw [hT]
  have haT : (Sum.inl (N - 1) : ℕ ⊕ ℕ) ∈ steps e := by
    rw [← hA]
    exact Param.inl_mem_steps.2 (colLen_mem_addRows e)
  refine ⟨Sum.inl (N - 1), by simp,
    (addRows_of_extreme hN hM hμ h (Param.inl_mem_steps.1 haT)).2, ea, ?_, fun s hs hout => ?_⟩
  · have hs₁ : Param.IsSimple ({Sum.inl (N - 1), Sum.inr 0, Sum.inr (N - 2)} : Finset (ℕ ⊕ ℕ))
        (P.node e) (Sum.inl (N - 1)) := by
      intro j hj hjv
      rw [ea] at hjv
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rfl
      · exact absurd (e0 ▸ hjv) n1
      · exact absurd (e1 ▸ hjv) n2
    have hs₂ : Param.IsSimple (steps oneBox) (P.node oneBox) (Sum.inr 0) := by
      intro j hj hjv
      rw [o0] at hjv
      rw [hone] at hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rfl
      · exact absurd (o1 ▸ hjv) n1
      · exact absurd (o2 ▸ hjv) n2
    rw [← hd, Param.stepGain, P.gain_of_simple hs₁, P.gain_of_simple hs₂, hone, erase_insert,
      erase_insert, prod_pair, prod_pair, ea, e0, e1, o0, o1, o2]
    all_goals simp <;> omega
  · simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · rfl
    all_goals
      refine absurd ?_ hout
      exact removeRow_mem_orthogonalLabels hμ (Param.inr_mem_steps.1 (mem_of_mem_erase
        (mem_of_mem_erase (hT ▸ (by simp : _ ∈ ({Sum.inl (N - 1), Sum.inr 0,
          Sum.inr (N - 2)} : Finset (ℕ ⊕ ℕ)))))))

/-- The ratio at the hook is that at the diagram `[1]`. -/
theorem ratio_hook :
    ∀ᶠ u in cofinite, P.ratio (steps (hookShape (M - 2) (N - 2)))
        (P.node (hookShape (M - 2) (N - 2))) u =
      P.ratio (steps oneBox) (P.node oneBox) u := by
  obtain ⟨ha, hA, -, -⟩ := lengths_hook hN hM
  have hμ := hook_mem_orthogonalLabels hN hM
  obtain ⟨hT, ea, e0, e1⟩ := node_hook hN hM hq hr
  obtain ⟨hone, o0, o1, o2, -⟩ := node_oneBox hN hM hq hr
  refine (isEffective_extreme hN hM hq hr hμ (by omega) (j := 1)
    (by rw [if_pos ⟨ha, hA⟩])).ratio.mono fun u hu => ?_
  rw [← hu, hT, hone, Param.ratio, Param.ratio]
  rw [prod_insert (by simp), prod_pair (by simp; omega), prod_insert (by simp), prod_pair (by simp),
    ea, e0, e1, o0, o1, o2]

/-- The neighbours of the hook in the set have one box less and the value of the step up is next
to `conj 0`. -/
theorem adjacent_hook (hμ : μ ∈ orthogonalLabels N M)
    (h : Adjacent (hookShape (M - 2) (N - 2)) μ) :
    μ.card + 1 = (hookShape (M - 2) (N - 2)).card ∧
      P.stepValue μ (hookShape (M - 2) (N - 2)) ≠ P.conj 0 ∧
      P.Adjacent (P.stepValue μ (hookShape (M - 2) (N - 2))) (P.conj 0) := by
  obtain ⟨ha, hA, -, -⟩ := lengths_hook hN hM
  have he := hook_mem_orthogonalLabels hN hM
  obtain ⟨hT, -, -, -⟩ := node_hook hN hM hq hr
  rcases Param.adjacent_iff.1 h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact absurd hμ (addRows_of_extreme hN hM he (by omega) hi).2
  have hv := Param.stepValue_addRow (P := P) (mem_addRows_removeRow hi)
  rw [addRow_removeRow hi, addContent_removeRow hi] at hv
  have hrow := rowLen_hook (M := M) hN
  refine ⟨card_removeRow hi, ?_⟩
  rw [hv, ← P.content_zero, conj_content_orthogonal hN hM hq hr, Param.Adjacent,
    ← P.content_add_one, ← P.content_sub_one]
  simp only [ne_eq, Param.content_eq_content_iff (show 2 ≤ N + M - 2 by omega) hq]
  have hi' := mem_remRows.1 hi
  rcases i.eq_zero_or_pos with rfl | hpos
  · refine ⟨fun hd => ?_, Or.inl ⟨-1, ?_⟩⟩ <;> simp only [remContent, ha] at *
    · have := Int.le_of_dvd (by omega) hd
      omega
    · omega
  · have hi2 : i = N - 2 := by
      rw [hrow i (by omega), hrow (i + 1) (by omega)] at hi'
      split_ifs at hi' <;> omega
    subst hi2
    refine ⟨fun hd => ?_, Or.inr ⟨0, ?_⟩⟩ <;>
      simp only [remContent, hrow (N - 2) (by omega),
        if_pos (show N - 2 < N - 1 by omega)] at *
    · have := Int.le_of_dvd (by omega) hd
      omega
    · omega

end Nodes

end TubaWenzl
