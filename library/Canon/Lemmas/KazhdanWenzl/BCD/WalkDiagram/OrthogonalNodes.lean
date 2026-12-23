/-
The nodes of the diagrams of an orthogonal fusion label set.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Hooks
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.OrthoSymplectic

/-!
# Equal nodes in an orthogonal fusion label set

Let `q ^ 2` be a primitive root of unity of order `l = N + M - 2` and `r = q ^ (N - 1)`. Then the
step back along the content `c` has the eigenvalue of `1 - N - c`, and contents matter modulo
`l`. At a diagram of `orthogonalLabels N M` with `a` columns and `A` rows two different steps
share a node only in three situations: the two steps in the first column for `N = 2 A`, the two
steps in the first row for `M = 2 a`, and the first step in the first row with the one below the
first column for `a + A = l`, that is at `[M]` for `N = 3`, at `[1 ^ N]` for `M = 3` and at the
hook `[M - 1, 1 ^ (N - 2)]`.

* `TubaWenzl.node_orthogonal`: the nodes as contents.
* `TubaWenzl.node_orthogonal_eq_cases`: the coincidences.
* `TubaWenzl.mem_steps_colPair`, `TubaWenzl.mem_steps_rowPair`: the first two occur.
* `TubaWenzl.isRightTwin_content_neg`, `TubaWenzl.isRightTwin_transpose_content`: the first two
  are at twin points.
-/

namespace TubaWenzl

open Finset

namespace Param

variable {k : Type*} [Field k] {P : Param k}

/-- Contents have the same eigenvalue exactly if they agree modulo the order of `q ^ 2`. -/
theorem content_eq_content_iff {l : ℕ} (hl : 2 ≤ l) (hq : IsPrimitiveRoot ((P.q : k) ^ 2) l)
    {a b : ℤ} : P.content a = P.content b ↔ (l : ℤ) ∣ a - b := by
  refine ⟨dvd_of_content_eq hq, fun h => content_eq_of_scale_eq (eta_ne_zero hl hq) ?_⟩
  rw [← hq.zpow_eq_one_iff_dvd, ← zpow_natCast (P.q : k) 2, ← zpow_mul, Nat.cast_ofNat,
    mul_sub, zpow_sub₀ P.q.ne_zero, div_eq_one_iff_eq (zpow_ne_zero _ P.q.ne_zero)] at h
  rw [P.scale_content, P.scale_content, h]

/-- Contents less than twice the order apart with the same eigenvalue differ by at most the
order. -/
theorem content_eq_cases {l : ℕ} (hq : IsPrimitiveRoot ((P.q : k) ^ 2) l) {a b : ℤ}
    (h : P.content a = P.content b) (hab : |a - b| < 2 * l) :
    a = b ∨ a = b + l ∨ b = a + l := by
  obtain ⟨t, ht⟩ := dvd_of_content_eq hq h
  rw [abs_lt, ht] at hab
  have h1 : t < 2 := lt_of_mul_lt_mul_left (a := (l : ℤ)) (by linarith [hab.2]) (by omega)
  have h2 : -2 < t := lt_of_mul_lt_mul_left (a := (l : ℤ)) (by linarith [hab.1]) (by omega)
  interval_cases t <;> omega

end Param

variable {N M i j : ℕ} {μ : YoungDiagram}

/-- A diagram is an orthogonal label when its first two columns and its first two rows fit in `N`
and `M`. -/
theorem mem_orthogonalLabels_iff :
    μ ∈ orthogonalLabels N M ↔
      μ.colLen 0 + μ.colLen 1 ≤ N ∧ μ.rowLen 0 + μ.rowLen 1 ≤ M :=
  Iff.rfl

/-- There is at most one row exactly when the second row is empty. -/
theorem colLen_le_one_iff : μ.colLen 0 ≤ 1 ↔ μ.rowLen 1 = 0 := by
  have := rowLen_le_iff (μ := μ) (i := 1) (j := 0)
  omega

/-- A diagram of the set has at most `N + M - 2` boxes in the first row and the first column,
counting the corner twice. -/
theorem rowLen_add_colLen_le (hN : 3 ≤ N) (hM : 3 ≤ M) (hμ : μ ∈ orthogonalLabels N M) :
    μ.rowLen 0 + μ.colLen 0 ≤ N + M - 2 := by
  obtain ⟨hc, hr⟩ := hμ
  have h1 := colLen_le_one_iff (μ := μ)
  have h2 := rowLen_le_iff (μ := μ) (i := 0) (j := 1)
  omega

/-- Where the bound of `rowLen_add_colLen_le` is attained. -/
theorem rowLen_add_colLen_eq_cases (hN : 3 ≤ N) (hM : 3 ≤ M) (hμ : μ ∈ orthogonalLabels N M)
    (h : μ.rowLen 0 + μ.colLen 0 = N + M - 2) :
    (N = 3 ∧ μ.rowLen 0 = M ∧ μ.rowLen 1 = 0 ∧ μ.colLen 0 = 1) ∨
      (M = 3 ∧ μ.colLen 0 = N ∧ μ.colLen 1 = 0 ∧ μ.rowLen 0 = 1) ∨
      (μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 1 ∧ μ.colLen 0 = N - 1 ∧ μ.colLen 1 = 1) := by
  obtain ⟨hc, hr⟩ := hμ
  have h1 := colLen_le_one_iff (μ := μ)
  have h2 := rowLen_le_iff (μ := μ) (i := 0) (j := 1)
  have h3 := rowLen_pos_iff (μ := μ) (i := 0)
  omega

/-- A box can always be added to the first row. -/
theorem zero_mem_addRows (μ : YoungDiagram) : 0 ∈ addRows μ :=
  mem_addRows.2 (Or.inl rfl)

/-- A box can always be added below the first column. -/
theorem colLen_mem_addRows (μ : YoungDiagram) : μ.colLen 0 ∈ addRows μ := by
  rcases Nat.eq_zero_or_pos (μ.colLen 0) with h | h
  · rw [h]
    exact zero_mem_addRows μ
  · rw [mem_addRows, rowLen_eq_zero_iff.2 le_rfl]
    exact Or.inr (rowLen_pos_iff.2 (by omega))

/-- The box below the first column has minus the length of that column as content. -/
theorem addContent_colLen (μ : YoungDiagram) :
    addContent μ (μ.colLen 0) = -(μ.colLen 0 : ℤ) := by
  simp [addContent, rowLen_eq_zero_iff.2 le_rfl]

/-- The box after the first row has the length of that row as content. -/
theorem addContent_zero (μ : YoungDiagram) : addContent μ 0 = (μ.rowLen 0 : ℤ) := by
  simp [addContent]

/-- Contents of two steps that add up to `1 - N`: the two steps in the first column. -/
theorem colPair_of_add (hμ : μ ∈ orthogonalLabels N M) (hi : i ∈ addRows μ)
    (hj : j ∈ remRows μ) (h : addContent μ i + remContent μ j = 1 - (N : ℤ)) :
    N = 2 * μ.colLen 0 ∧ μ.colLen 1 < μ.colLen 0 ∧ i = μ.colLen 0 ∧
      j = μ.colLen 0 - 1 := by
  have hsum := hμ.1
  have := addRow_cases hi
  have := removeRow_cases hj
  have := μ.colLen_anti 0 1 (Nat.zero_le 1)
  have h0 := rowLen_le_iff (μ := μ) (i := j) (j := 1)
  simp only [addContent, remContent] at h
  omega

/-- Contents of two steps that add up to `M - 1`: the two steps in the first row. -/
theorem rowPair_of_add (hμ : μ ∈ orthogonalLabels N M) (hj : j ∈ remRows μ)
    (h : addContent μ i + remContent μ j = (M : ℤ) - 1) :
    M = 2 * μ.rowLen 0 ∧ μ.rowLen 1 < μ.rowLen 0 ∧ i = 0 ∧ j = 0 := by
  have hsum := hμ.2
  have hj' := mem_remRows.1 hj
  have h01 := μ.rowLen_anti 0 1 (Nat.zero_le 1)
  simp only [addContent, remContent] at h
  rcases i.eq_zero_or_pos with rfl | hi <;> rcases j.eq_zero_or_pos with rfl | hj0
  · rw [zero_add] at hj'
    omega
  · have := μ.rowLen_anti 1 j hj0
    omega
  · have := μ.rowLen_anti 1 i hi
    omega
  · have := μ.rowLen_anti 1 i hi
    have := μ.rowLen_anti 1 j hj0
    omega

section Nodes

variable {k : Type*} [Field k] {P : Param k}
  (hN : 3 ≤ N) (hM : 3 ≤ M) (hq : IsPrimitiveRoot ((P.q : k) ^ 2) (N + M - 2))
  (hr : (P.r : k) = (P.q : k) ^ (N - 1))
include hN hM hq hr

/-- The step back along a content is a content. -/
theorem conj_content_orthogonal (c : ℤ) :
    P.conj (P.content c) = P.content (1 - (N : ℤ) - c) := by
  rw [Param.conj_content (Param.eta_ne_zero (by omega) hq) (n := (N : ℤ) - 1)]
  · rw [neg_sub]
  · rw [hr, ← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    omega

/-- The nodes as contents. -/
theorem node_orthogonal (μ : YoungDiagram) (s : ℕ ⊕ ℕ) :
    P.node μ s = P.content
      (Sum.elim (fun i => addContent μ i) (fun i => 1 - (N : ℤ) - remContent μ i) s) := by
  rcases s with i | i
  · rfl
  · exact conj_content_orthogonal hN hM hq hr _

/-- **The coincidences of the nodes.** -/
theorem node_orthogonal_eq_cases (hμ : μ ∈ orthogonalLabels N M) {s t : ℕ ⊕ ℕ}
    (hs : s ∈ steps μ) (ht : t ∈ steps μ) (e : P.node μ t = P.node μ s) :
    t = s ∨
      (N = 2 * μ.colLen 0 ∧ μ.colLen 1 < μ.colLen 0 ∧
        s(s, t) = s(Sum.inl (μ.colLen 0), Sum.inr (μ.colLen 0 - 1))) ∨
      (M = 2 * μ.rowLen 0 ∧ μ.rowLen 1 < μ.rowLen 0 ∧ s(s, t) = s(Sum.inl 0, Sum.inr 0)) ∨
      (μ.rowLen 0 + μ.colLen 0 = N + M - 2 ∧
        s(s, t) = s(Sum.inl 0, Sum.inl (μ.colLen 0))) := by
  rw [node_orthogonal hN hM hq hr, node_orthogonal hN hM hq hr] at e
  have hle := rowLen_add_colLen_le hN hM hμ
  have hcr := hμ
  rw [mem_orthogonalLabels_iff] at hcr
  have mixed : ∀ i ∈ addRows μ, ∀ j ∈ remRows μ,
      P.content (addContent μ i) = P.content (1 - (N : ℤ) - remContent μ j) →
      addContent μ i + remContent μ j = 1 - (N : ℤ) ∨
        addContent μ i + remContent μ j = (M : ℤ) - 1 := by
    intro i hi j hj e
    obtain ⟨b1, b2⟩ := addContent_bounds hi le_rfl le_rfl
    obtain ⟨b3, b4⟩ := remContent_bounds hj le_rfl le_rfl
    have := Param.content_eq_cases hq e (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  rcases s with i | i <;> rcases t with j | j <;>
    simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs ht <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at e
  · obtain ⟨b1, b2⟩ := addContent_bounds hs le_rfl le_rfl
    obtain ⟨b3, b4⟩ := addContent_bounds ht le_rfl le_rfl
    rcases Param.content_eq_cases hq e (abs_lt.2 ⟨by omega, by omega⟩) with h | h | h
    · exact Or.inl (congrArg _ (addContent_injective μ h))
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
      have hi : i = μ.colLen 0 := addContent_injective μ (by rw [addContent_colLen]; omega)
      have hj : j = 0 := addContent_injective μ (by rw [addContent_zero]; omega)
      rw [hi, hj]
      exact Sym2.eq_swap
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
      have hj : j = μ.colLen 0 := addContent_injective μ (by rw [addContent_colLen]; omega)
      have hi : i = 0 := addContent_injective μ (by rw [addContent_zero]; omega)
      rw [hi, hj]
  · refine Or.inr ?_
    rcases mixed i hs j ht e.symm with h | h
    · obtain ⟨h1, h2, rfl, rfl⟩ := colPair_of_add hμ hs ht h
      exact Or.inl ⟨h1, h2, rfl⟩
    · obtain ⟨h1, h2, rfl, rfl⟩ := rowPair_of_add hμ ht h
      exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)
  · refine Or.inr ?_
    rcases mixed j ht i hs e with h | h
    · obtain ⟨h1, h2, rfl, rfl⟩ := colPair_of_add hμ ht hs h
      exact Or.inl ⟨h1, h2, Sym2.eq_swap⟩
    · obtain ⟨h1, h2, rfl, rfl⟩ := rowPair_of_add hμ hs h
      exact Or.inr (Or.inl ⟨h1, h2, Sym2.eq_swap⟩)
  · obtain ⟨b1, b2⟩ := remContent_bounds hs le_rfl le_rfl
    obtain ⟨b3, b4⟩ := remContent_bounds ht le_rfl le_rfl
    have := Param.eq_of_content_eq hq e (abs_lt.2 ⟨by omega, by omega⟩)
    exact Or.inl (congrArg _ (remContent_injective μ (by omega)))

/-- The two steps in the first column for `N = 2 A`. -/
theorem mem_steps_colPair (hA : N = 2 * μ.colLen 0) (hlt : μ.colLen 1 < μ.colLen 0) :
    Sum.inl (μ.colLen 0) ∈ steps μ ∧ Sum.inr (μ.colLen 0 - 1) ∈ steps μ ∧
      P.node μ (Sum.inl (μ.colLen 0)) = P.content (-(μ.colLen 0 : ℤ)) ∧
      P.node μ (Sum.inr (μ.colLen 0 - 1)) = P.content (-(μ.colLen 0 : ℤ)) := by
  have hpos : 0 < μ.colLen 0 := by omega
  have h1 := rowLen_le_iff (μ := μ) (i := μ.colLen 0 - 1) (j := 1)
  have h2 : 0 < μ.rowLen (μ.colLen 0 - 1) := rowLen_pos_iff.2 (by omega)
  refine ⟨Param.inl_mem_steps.2 (colLen_mem_addRows μ), Param.inr_mem_steps.2 ?_, ?_, ?_⟩
  · refine mem_remRows.2 ?_
    rw [rowLen_eq_zero_iff.2 (by omega)]
    exact h2
  · exact congrArg P.content (addContent_colLen μ)
  · rw [node_orthogonal hN hM hq hr, Sum.elim_inr]
    congr 1
    simp only [remContent]
    omega

/-- The two steps in the first row for `M = 2 a`. -/
theorem mem_steps_rowPair (ha : M = 2 * μ.rowLen 0) (hlt : μ.rowLen 1 < μ.rowLen 0) :
    Sum.inl 0 ∈ steps μ ∧ Sum.inr 0 ∈ steps μ ∧
      P.node μ (Sum.inl 0) = P.content (μ.rowLen 0 : ℤ) ∧
      P.node μ (Sum.inr 0) = P.content (μ.rowLen 0 : ℤ) := by
  refine ⟨Param.inl_mem_steps.2 (zero_mem_addRows μ),
    Param.inr_mem_steps.2 (mem_remRows.2 hlt), congrArg P.content (addContent_zero μ), ?_⟩
  rw [node_orthogonal hN hM hq hr, Sum.elim_inr, Param.content_eq_content_iff (by omega) hq]
  refine ⟨-1, ?_⟩
  simp only [remContent]
  omega

/-- For `N = 2 A` the content `-A` is a right twin point. -/
theorem isRightTwin_content_neg {A : ℕ} (hA : N = 2 * A) :
    P.IsRightTwin (P.content (-(A : ℤ))) where
  conj_eq := by
    rw [conj_content_orthogonal hN hM hq hr, ← P.content_add_one]
    congr 1
    omega
  scale_eq := by
    rw [P.scale_content, hr, ← pow_succ', ← zpow_natCast (P.q : k) (_ + 1), ← zpow_neg]
    congr 1
    omega
  right_right_ne := by
    rw [← P.content_add_one, ← P.content_add_one]
    intro e
    have := Param.eq_of_content_eq hq e (abs_lt.2 ⟨by omega, by omega⟩)
    omega

/-- For `M = 2 a` and `q ^ l = -1` the content `a` is a left twin point. -/
theorem isRightTwin_transpose_content {a : ℕ} (ha : M = 2 * a)
    (hs : (P.q : k) ^ (N + M - 2) = -1) :
    P.transpose.IsRightTwin (P.content (a : ℤ)) where
  conj_eq := by
    rw [P.transpose_conj, P.transpose_right, conj_content_orthogonal hN hM hq hr,
      ← P.content_sub_one, Param.content_eq_content_iff (by omega) hq]
    exact ⟨-1, by omega⟩
  scale_eq := by
    rw [P.transpose_scale, P.scale_content, P.transpose_q, P.transpose_r, hr,
      show (2 : ℤ) * (a : ℤ) = (M : ℤ) by omega, zpow_natCast]
    refine eq_inv_of_mul_eq_one_left ?_
    have hq0 := P.q.ne_zero
    have e : (P.q : k) ^ M * (P.q : k) ^ (N - 1) = -(P.q : k) := by
      rw [← pow_add, show M + (N - 1) = N + M - 2 + 1 by omega, pow_succ, hs, neg_one_mul]
    linear_combination (-(P.q : k)⁻¹) * e + mul_inv_cancel₀ hq0
  right_right_ne := by
    rw [P.transpose_right, P.transpose_right, ← P.content_sub_one, ← P.content_sub_one]
    intro e
    have := Param.eq_of_content_eq hq e (abs_lt.2 ⟨by omega, by omega⟩)
    omega

end Nodes

end TubaWenzl
