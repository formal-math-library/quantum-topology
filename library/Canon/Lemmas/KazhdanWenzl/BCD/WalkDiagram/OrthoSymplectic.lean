/-
The walk rule of the ortho-symplectic fusion label sets.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Symplectic

/-!
# The ortho-symplectic fusion label sets

For odd `N`, a primitive root of unity `q` of order `N + 2 M` and `r = q ^ (N - 1)` the diagrams
with at most `N` boxes in the first two columns and at most `M` columns are regular. The step
back along the content `c` has the eigenvalue of `1 - N - c`; two corners of one diagram whose
contents add up to `1 - N` are the boxes below the first two columns when these are full, and
there the gains vanish.

* `TubaWenzl.isRegular_orthoSymplecticLabels`: the regularity.
-/

namespace TubaWenzl

open Finset

variable {k : Type*} [Field k] {N M : ℕ}

/-- A label has at most `N` boxes in two columns and at most `M` columns. -/
theorem mem_orthoSymplecticLabels_iff {μ : YoungDiagram} :
    μ ∈ orthoSymplecticLabels N M ↔ μ.colLen 0 + μ.colLen 1 ≤ N ∧ μ.rowLen 0 ≤ M :=
  Iff.rfl

/-- Where in the first two columns a box can be added. -/
theorem addRow_cases {μ : YoungDiagram} {i : ℕ} (hi : i ∈ addRows μ) :
    μ.rowLen i = 0 ∧ i = μ.colLen 0 ∨ μ.rowLen i = 1 ∧ i = μ.colLen 1 ∨
      2 ≤ μ.rowLen i ∧ i < μ.colLen 1 := by
  have h := mem_addRows.1 hi
  have h0 := rowLen_le_iff (μ := μ) (i := i) (j := 0)
  have h1 := rowLen_le_iff (μ := μ) (i := i) (j := 1)
  have h0' := rowLen_le_iff (μ := μ) (i := i - 1) (j := 0)
  have h1' := rowLen_le_iff (μ := μ) (i := i - 1) (j := 1)
  omega

/-- Where in the first two columns a box can be removed. -/
theorem removeRow_cases {μ : YoungDiagram} {i : ℕ} (hi : i ∈ remRows μ) :
    μ.rowLen i = 1 ∧ i + 1 = μ.colLen 0 ∨ 2 ≤ μ.rowLen i ∧ i < μ.colLen 1 := by
  have h := mem_remRows.1 hi
  have h0 := rowLen_le_iff (μ := μ) (i := i) (j := 0)
  have h1 := rowLen_le_iff (μ := μ) (i := i) (j := 1)
  have h0' := rowLen_le_iff (μ := μ) (i := i + 1) (j := 0)
  omega

/-- The ortho-symplectic fusion label sets are regular for their parameters. -/
theorem isRegular_orthoSymplecticLabels (P : Param k) (hN : Odd N) (hM : 1 ≤ M)
    (hq : IsPrimitiveRoot (P.q : k) (N + 2 * M))
    (hr : (P.r : k) = (P.q : k) ^ (N - 1)) :
    P.IsRegular (orthoSymplecticLabels N M) := by
  obtain ⟨t, rfl⟩ := hN
  have hq2 : IsPrimitiveRoot ((P.q : k) ^ 2) (2 * t + 1 + 2 * M) :=
    hq.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨t + M, by ring⟩)
  have hη := Param.eta_ne_zero (by omega) hq2
  have hr2 : (P.r : k) ^ 2 = (P.q : k) ^ (2 * (2 * (t : ℤ))) := by
    rw [hr, ← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    omega
  have hnode := Param.node_eq_content hη hr2
  have heq : ∀ {a b : ℤ}, P.content a = P.content b →
      -(2 * (t : ℤ) + M) ≤ a → a ≤ M → -(2 * (t : ℤ) + M) ≤ b → b ≤ M → a = b :=
    fun h ha ha' hb hb' => Param.eq_of_content_eq hq2 h
      (abs_lt.2 ⟨by push_cast; omega, by push_cast; omega⟩)
  -- corners with contents adding up to `1 - N`
  have hpair : ∀ μ ∈ orthoSymplecticLabels (2 * t + 1) M, ∀ i ∈ addRows μ, ∀ j ∈ remRows μ,
      addContent μ i ≠ -(2 * (t : ℤ)) - remContent μ j := by
    intro μ hμ i hi j hj
    have := addRow_cases hi
    have := removeRow_cases hj
    have := hμ.1
    have := μ.colLen_anti 0 1 (Nat.zero_le 1)
    simp only [addContent, remContent]
    omega
  have hA : ∀ {μ : YoungDiagram}, μ ∈ orthoSymplecticLabels (2 * t + 1) M →
      μ.colLen 0 ≤ 2 * t + 1 := fun hμ => (Nat.le_add_right _ _).trans hμ.1
  have hinj : ∀ μ ∈ orthoSymplecticLabels (2 * t + 1) M,
      Set.InjOn (P.node μ) (steps μ) := by
    intro μ hμ s hs u hu e
    rw [hnode, hnode] at e
    rcases s with i | i <;> rcases u with j | j <;>
      simp only [mem_coe, steps, inl_mem_disjSum, inr_mem_disjSum] at hs hu <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e
    · have := addContent_bounds hs (hA hμ) hμ.2
      have := addContent_bounds hu (hA hμ) hμ.2
      exact congrArg _ (addContent_injective μ (heq e (by omega) (by omega) (by omega) (by omega)))
    · have := addContent_bounds hs (hA hμ) hμ.2
      have := remContent_bounds hu (hA hμ) hμ.2
      exact absurd (heq e (by omega) (by omega) (by omega) (by omega)) (hpair μ hμ i hs j hu)
    · have := remContent_bounds hs (hA hμ) hμ.2
      have := addContent_bounds hu (hA hμ) hμ.2
      exact absurd (heq e (by omega) (by omega) (by omega) (by omega)).symm
        (hpair μ hμ j hu i hs)
    · have := remContent_bounds hs (hA hμ) hμ.2
      have := remContent_bounds hu (hA hμ) hμ.2
      have := heq e (by omega) (by omega) (by omega) (by omega)
      exact congrArg _ (remContent_injective μ (by omega))
  refine Param.IsRegular.of_injOn ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mem_orthoSymplecticLabels_iff, YoungDiagram.colLen_bot, YoungDiagram.colLen_bot,
      YoungDiagram.rowLen_bot]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · intro μ hμ ν hν
    exact ⟨(Nat.add_le_add (colLen_mono hν 0) (colLen_mono hν 1)).trans hμ.1,
      (rowLen_mono hν 0).trans hμ.2⟩
  · exact hinj
  · intro μ hμ i hi hout
    rw [mem_orthoSymplecticLabels_iff, colLen_addRow hi, colLen_addRow hi,
      rowLen_addRow hi] at hout
    have hcases := addRow_cases hi
    have hAB := μ.colLen_anti 0 1 (Nat.zero_le 1)
    by_cases hM' : addContent μ i = (M : ℤ)
    · refine Param.gain_eq_zero_of_num hη (hinj μ hμ) hi (Or.inr ?_)
      rw [P.scale_content, hM', show (2 : ℤ) * (M : ℤ) = ((2 * M : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, sub_eq_zero, hr, ← mul_inv]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ', ← pow_add, ← hq.pow_eq_one]
      congr 1
      omega
    · have hcol : μ.colLen 0 + μ.colLen 1 = 2 * t + 1 ∧
          (μ.rowLen i = 0 ∧ i = μ.colLen 0 ∨ μ.rowLen i = 1 ∧ i = μ.colLen 1) := by
        have := hμ.1
        have := hμ.2
        simp only [addContent] at hM'
        have hl0 := μ.rowLen_anti 0 i (Nat.zero_le i)
        split_ifs at hout <;> (try subst i) <;> omega
      obtain ⟨hsum, hcol⟩ := hcol
      have hlt : μ.colLen 1 < μ.colLen 0 := by omega
      have hB : μ.colLen 1 ∈ addRows μ ∧ μ.rowLen (μ.colLen 1) = 1 := by
        have h1 := rowLen_le_iff (μ := μ) (i := μ.colLen 1) (j := 1)
        have h0 := rowLen_le_iff (μ := μ) (i := μ.colLen 1) (j := 0)
        have h1' := rowLen_le_iff (μ := μ) (i := μ.colLen 1 - 1) (j := 1)
        rw [mem_addRows]
        omega
      have hA' : μ.colLen 0 ∈ addRows μ ∧ μ.rowLen (μ.colLen 0) = 0 := by
        have h0 := rowLen_le_iff (μ := μ) (i := μ.colLen 0) (j := 0)
        have h0' := rowLen_le_iff (μ := μ) (i := μ.colLen 0 - 1) (j := 0)
        rw [mem_addRows]
        omega
      obtain ⟨j, hj, hji⟩ : ∃ j ∈ addRows μ, addContent μ j + addContent μ i = -(2 * (t : ℤ)) ∧
          addContent μ j ≠ addContent μ i := by
        simp only [addContent]
        rcases hcol with ⟨hl, he⟩ | ⟨hl, he⟩
        · exact ⟨_, hB.1, by rw [hl, hB.2]; push_cast; omega⟩
        · exact ⟨_, hA'.1, by rw [hl, hA'.2]; push_cast; omega⟩
      refine Param.stepGain_eq_zero_of_conj (Param.inl_mem_steps.2 hj) (fun e => ?_) ?_
      · have := addContent_bounds hi (hA hμ) hμ.2
        have := addContent_bounds hj (hA hμ) hμ.2
        exact hji.2 (heq e (by omega) (by omega) (by omega) (by omega))
      · show P.conj (P.content _) = P.content _
        rw [Param.conj_content hη hr2]
        congr 1
        omega
  · intro μ hμ i hi hν
    have hc := remContent_bounds (mem_remRows_addRow hi) (hA hν) hν.2
    rw [remContent_addRow hi] at hc
    by_cases hself : 2 * addContent μ i = -(2 * (t : ℤ))
    · left
      rw [Param.conj_content hη hr2]
      congr 1
      omega
    rw [Param.conj_content hη hr2, ← P.content_add_one, ← P.content_sub_one]
    refine Or.inr ⟨fun s hs e => ?_,
      fun e => by have := heq e (by omega) (by omega) (by omega) (by omega); omega,
      fun e => by have := heq e (by omega) (by omega) (by omega) (by omega); omega⟩
    rw [hnode] at e
    rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e
    · have := addContent_bounds hs (hA hμ) hμ.2
      have he := heq e (by omega) (by omega) (by omega) (by omega)
      have h1 := addRow_cases hi
      have h2 := addRow_cases hs
      have h3 := μ.colLen_anti 0 1 (Nat.zero_le 1)
      have h4 := hν.1
      rw [colLen_addRow hi, colLen_addRow hi] at h4
      have h5 : i = j → addContent μ j = addContent μ i := fun e => by rw [e]
      simp only [addContent] at hself he h5
      split_ifs at h4 <;> omega
    · have := remContent_bounds hs (hA hμ) hμ.2
      have := heq e (by omega) (by omega) (by omega) (by omega)
      exact addContent_ne_remContent hi hs (by omega)
  · intro μ hμ x hx y hy e he h
    have := cellContent_bounds hx (hA hμ) hμ.2
    have := cellContent_bounds hy (hA hμ) hμ.2
    exact heq h (by omega) (by omega) (by omega) (by omega)

end TubaWenzl
