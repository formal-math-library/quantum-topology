/-
The orthogonal fusion label sets are regular inside.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.OrthogonalNodes

/-!
# The steps inside the orthogonal fusion label sets

For `q ^ 2` of order `N + M - 2` and `r = q ^ (N - 1)` the steps inside the orthogonal fusion
label set have different eigenvalues, except at two kinds of twin points: the content `-N / 2` at
the foot of a first column of `N / 2` boxes and the content `M / 2` at the end of a first row of
`M / 2` boxes.

* `TubaWenzl.isRegularInside_orthogonalLabels`: the regularity inside, from
  `TubaWenzl.node_eq_orthogonal`, `TubaWenzl.twin_orthogonal`,
  `TubaWenzl.self_or_apart_orthogonal`, `TubaWenzl.content_eq_orthogonal`,
  `TubaWenzl.lower_orthogonal`.
* `TubaWenzl.dvd_of_isTwin_content`: the contents of the twin points.
-/

namespace TubaWenzl

open Finset

variable {k : Type*} [Field k] {N M : ℕ} {P : Param k}

/-- A multiple of `l` strictly within twice `l` is `-l`, zero or `l`. -/
private theorem eq_of_dvd_of_lt {l x : ℤ} (h : l ∣ x) (h1 : -(2 * l) < x) (h2 : x < 2 * l) :
    x = -l ∨ x = 0 ∨ x = l := by
  obtain ⟨j, rfl⟩ := h
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have : -2 < j := by nlinarith
    exact Or.inl (by rw [show j = -1 by omega]; ring)
  · exact Or.inr (Or.inl (mul_zero l))
  · have : j < 2 := by nlinarith
    exact Or.inr (Or.inr (by rw [show j = 1 by omega, mul_one]))

/-- The contents at the two ends of the first two columns, and all others. -/
theorem addContent_column_cases {μ : YoungDiagram} {i : ℕ} (hi : i ∈ addRows μ) :
    (i = μ.colLen 0 ∧ μ.rowLen i = 0 ∧ addContent μ i = -(μ.colLen 0 : ℤ)) ∨
      (i = μ.colLen 1 ∧ μ.rowLen i = 1 ∧ μ.colLen 1 < μ.colLen 0 ∧
        addContent μ i = 1 - (μ.colLen 1 : ℤ)) ∨
      (2 ≤ μ.rowLen i ∧ i < μ.colLen 1 ∧ 3 - (μ.colLen 1 : ℤ) ≤ addContent μ i) := by
  have := addRow_cases hi
  have := rowLen_le_iff (μ := μ) (i := i) (j := 0)
  simp only [addContent]
  omega

/-- A removable box is at the foot of a longer first column or has larger content. -/
theorem remContent_column_cases {μ : YoungDiagram} {i : ℕ} (hi : i ∈ remRows μ) :
    (i + 1 = μ.colLen 0 ∧ μ.colLen 1 < μ.colLen 0 ∧
        remContent μ i = 1 - (μ.colLen 0 : ℤ)) ∨
      (i < μ.colLen 1 ∧ 2 - (μ.colLen 1 : ℤ) ≤ remContent μ i) := by
  have := removeRow_cases hi
  have := rowLen_le_iff (μ := μ) (i := i) (j := 1)
  simp only [remContent]
  omega

/-- The contents at the ends of the first two rows, and all others. -/
theorem addContent_row_cases {μ : YoungDiagram} {i : ℕ} (hi : i ∈ addRows μ) :
    (i = 0 ∧ addContent μ i = (μ.rowLen 0 : ℤ)) ∨
      (i = 1 ∧ μ.rowLen 1 < μ.rowLen 0 ∧ addContent μ i = (μ.rowLen 1 : ℤ) - 1) ∨
      (2 ≤ i ∧ addContent μ i ≤ (μ.rowLen 1 : ℤ) - 3) := by
  have h := mem_addRows.1 hi
  simp only [addContent]
  match i, h with
  | 0, _ => simp
  | 1, h => simp at h; omega
  | n + 2, h =>
    have := μ.rowLen_anti 1 (n + 2 - 1) (by omega)
    omega

/-- A removable box ends a longer first row or has smaller content. -/
theorem remContent_row_cases {μ : YoungDiagram} {i : ℕ} (hi : i ∈ remRows μ) :
    (i = 0 ∧ μ.rowLen 1 < μ.rowLen 0 ∧ remContent μ i = (μ.rowLen 0 : ℤ) - 1) ∨
      (1 ≤ i ∧ remContent μ i ≤ (μ.rowLen 1 : ℤ) - 2) := by
  have h := mem_remRows.1 hi
  simp only [remContent]
  match i, h with
  | 0, h => simp at h; omega
  | n + 1, h =>
    have := μ.rowLen_anti 1 (n + 1) (by omega)
    omega

/-- A step that adds a box stays in the set: what this says about the first two columns and
rows. -/
theorem bounds_of_addRow_mem {μ : YoungDiagram} {i : ℕ} (hi : i ∈ addRows μ)
    (hν : addRow μ i ∈ orthogonalLabels N M) :
    ((μ.rowLen i = 0 ∨ μ.rowLen i = 1) → μ.colLen 0 + μ.colLen 1 + 1 ≤ N) ∧
      ((i = 0 ∨ i = 1) → μ.rowLen 0 + μ.rowLen 1 + 1 ≤ M) := by
  have := addRow_cases hi
  obtain ⟨h1, h2⟩ := mem_orthogonalLabels_iff.1 hν
  rw [colLen_addRow hi, colLen_addRow hi] at h1
  rw [rowLen_addRow hi, rowLen_addRow hi] at h2
  constructor
  · intro h
    split_ifs at h1 <;> omega
  · rintro (rfl | rfl) <;> simp at h2 <;> omega

section

variable (hN : 3 ≤ N) (hM : 3 ≤ M) (hq : IsPrimitiveRoot ((P.q : k) ^ 2) (N + M - 2))
  (hr : (P.r : k) = (P.q : k) ^ (N - 1)) (hs : Even M → (P.q : k) ^ (N + M - 2) = -1)

include hN hM hq hr hs in
/-- The contents of the twin points. -/
theorem dvd_of_isTwin_content (h2 : (2 : k) ≠ 0) {c : ℤ} (h : P.IsTwin (P.content c)) :
    (2 * ((N + M - 2 : ℕ) : ℤ)) ∣ 2 * c + N ∨ (2 * ((N + M - 2 : ℕ) : ℤ)) ∣ 2 * c - M := by
  have hqr : ((P.q : k) * P.r) = (P.q : k) ^ (N : ℤ) := by
    rw [hr, ← pow_succ', zpow_natCast]
    congr 1
    omega
  have hl : ((P.q : k) ^ (N + M - 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one]
  have key : ∀ j : ℤ, (P.q : k) ^ (j * ((N + M - 2 : ℕ) : ℤ)) =
      ((P.q : k) ^ (N + M - 2)) ^ j := fun j => by rw [mul_comm, zpow_mul, zpow_natCast]
  have hone : ∀ {x : k}, x ^ 2 = 1 → ∀ j : ℤ, x ^ (2 * j) = 1 := fun hx j => by
    rw [zpow_mul, zpow_ofNat, hx, one_zpow]
  rcases h with h | h
  · have e := h.conj_eq
    rw [conj_content_orthogonal hN hM hq hr, ← P.content_add_one,
      Param.content_eq_content_iff (by omega : 2 ≤ N + M - 2) hq,
      show 1 - (N : ℤ) - c - (c + 1) = -(2 * c + N) by ring,
      dvd_neg] at e
    obtain ⟨j, hj⟩ := e
    refine Or.inl ?_
    have e1 := h.scale_eq
    rw [P.scale_content, hqr, ← mul_eq_one_iff_eq_inv₀ (zpow_ne_zero _ P.q.ne_zero),
      ← zpow_add₀ P.q.ne_zero, hj, mul_comm, key] at e1
    rcases Int.even_or_odd' j with ⟨m, rfl | rfl⟩
    · exact ⟨m, by rw [hj]; ring⟩
    · rw [zpow_add_one₀ (pow_ne_zero _ P.q.ne_zero), hone hl, one_mul] at e1
      rcases Nat.even_or_odd M with hM' | ⟨t, ht⟩
      · rw [hs hM'] at e1
        exact absurd (by linear_combination -e1 : (2 : k) = 0) h2
      · exfalso
        have : 2 * c + N = 2 * (((N + M - 2 : ℕ) : ℤ) * m) + ((N + M - 2 : ℕ) : ℤ) := by
          rw [hj]; ring
        omega
  · have e := h.conj_eq
    rw [Param.transpose_conj, conj_content_orthogonal hN hM hq hr, Param.transpose_right,
      ← P.content_sub_one, Param.content_eq_content_iff (by omega : 2 ≤ N + M - 2) hq,
      show 1 - (N : ℤ) - c - (c - 1) = -(2 * c - M + ((N + M - 2 : ℕ) : ℤ)) by omega,
      dvd_neg] at e
    obtain ⟨j, hj⟩ := e
    refine Or.inr ?_
    have e1 := h.scale_eq
    rw [Param.transpose_scale, P.scale_content, Param.transpose_q, Param.transpose_r, neg_mul,
      inv_neg, mul_inv, inv_inv] at e1
    have e2 : (P.q : k) ^ (2 * c + (N : ℤ) - 2) = -1 := by
      rw [show (2 * c + (N : ℤ) - 2) = 2 * c + ((N - 1 : ℕ) : ℤ) + -1 by omega,
        zpow_add₀ P.q.ne_zero, zpow_add₀ P.q.ne_zero, e1, zpow_natCast, ← hr, zpow_neg_one]
      have := P.q.ne_zero
      have := P.r.ne_zero
      field_simp
    rw [show 2 * c + (N : ℤ) - 2 = j * ((N + M - 2 : ℕ) : ℤ) by
      rw [mul_comm j, ← hj]; omega,
      key] at e2
    rcases Int.even_or_odd' j with ⟨m, rfl | rfl⟩
    · rw [hone hl] at e2
      exact absurd (by linear_combination e2 : (2 : k) = 0) h2
    · exact ⟨m, by linear_combination hj⟩

include hN hM hq hr in
/-- The content `-N / 2` is a twin point. -/
private theorem isTwin_content_right {c : ℤ} (hc : 2 * c + N = 0) : P.IsTwin (P.content c) :=
  Or.inl (by
    have := isRightTwin_content_neg hN hM hq hr (A := (-c).toNat) (by omega)
    rwa [show -((((-c).toNat : ℕ)) : ℤ) = c by omega] at this)

include hN hM hq hr hs in
/-- The content `M / 2` is a twin point. -/
private theorem isTwin_content_left {c : ℤ} (hc : 2 * c = M) : P.IsTwin (P.content c) :=
  Or.inr (by
    have := isRightTwin_transpose_content hN hM hq hr (a := c.toNat) (by omega)
      (hs ⟨c.toNat, by omega⟩)
    rwa [show ((c.toNat : ℕ) : ℤ) = c by omega] at this)

include hN hM hq hr hs in
/-- Two steps from a diagram of the set, one of them within the set, have one node only as the
pair at a twin point. -/
theorem node_eq_orthogonal : ∀ μ ∈ orthogonalLabels N M, ∀ s ∈ steps μ,
    Param.target μ s ∈ orthogonalLabels N M → ∀ t ∈ steps μ, P.node μ t = P.node μ s →
      t = s ∨ P.IsTwin (P.node μ s) ∧ t.isLeft ≠ s.isLeft ∧
        ∀ l ∈ steps μ, P.node μ l = P.node μ s → l = s ∨ l = t := by
  intro μ hμ s hs' hS t ht e
  obtain ⟨h1, h2⟩ := mem_orthogonalLabels_iff.1 hμ
  -- the extreme pair leaves the set
  have hext : μ.rowLen 0 + μ.colLen 0 = N + M - 2 →
      s ≠ Sum.inl 0 ∧ s ≠ Sum.inl (μ.colLen 0) := by
    intro hl
    have hc := rowLen_add_colLen_eq_cases hN hM hμ hl
    have hz := rowLen_le_iff (μ := μ) (i := μ.colLen 0) (j := 0)
    constructor <;> rintro rfl
    · obtain ⟨g1, g2⟩ := bounds_of_addRow_mem (Param.inl_mem_steps.1 hs') hS
      omega
    · obtain ⟨g1, g2⟩ := bounds_of_addRow_mem (Param.inl_mem_steps.1 hs') hS
      omega
  have pairs : ∀ {u}, u ∈ steps μ → P.node μ u = P.node μ s → u = s ∨
      (N = 2 * μ.colLen 0 ∧ μ.colLen 1 < μ.colLen 0 ∧
        (s = Sum.inl (μ.colLen 0) ∧ u = Sum.inr (μ.colLen 0 - 1) ∨
          s = Sum.inr (μ.colLen 0 - 1) ∧ u = Sum.inl (μ.colLen 0))) ∨
      (M = 2 * μ.rowLen 0 ∧ μ.rowLen 1 < μ.rowLen 0 ∧
        (s = Sum.inl 0 ∧ u = Sum.inr 0 ∨ s = Sum.inr 0 ∧ u = Sum.inl 0)) := by
    intro u hu eu
    rcases node_orthogonal_eq_cases hN hM hq hr hμ hs' hu eu with h | ⟨a, b, h⟩ | ⟨a, b, h⟩ |
      ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, b, Sym2.eq_iff.1 h⟩)
    · exact Or.inr (Or.inr ⟨a, b, Sym2.eq_iff.1 h⟩)
    · rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨h', -⟩
      exacts [((hext a).1 h').elim, ((hext a).2 h').elim]
  refine (pairs ht e).imp_right fun hp => ⟨?_, ?_, fun l hl el => ?_⟩
  · rcases hp with ⟨hA, hlt, hp⟩ | ⟨ha, hlt, hp⟩
    · obtain ⟨-, -, e1, e2⟩ := mem_steps_colPair hN hM hq hr hA hlt
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [e1, e2] <;>
        exact Or.inl (isRightTwin_content_neg hN hM hq hr hA)
    · obtain ⟨-, -, e1, e2⟩ := mem_steps_rowPair hN hM hq hr ha hlt
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [e1, e2] <;>
        exact Or.inr (isRightTwin_transpose_content hN hM hq hr ha (hs ⟨μ.rowLen 0, by omega⟩))
  · rcases hp with ⟨-, -, hp⟩ | ⟨-, -, hp⟩ <;> rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · refine (pairs hl el).imp_right fun hp' => ?_
    rcases hp with ⟨hA, _, hp⟩ | ⟨ha, _, hp⟩ <;>
      rcases hp' with ⟨hA', _, hp'⟩ | ⟨ha', _, hp'⟩ <;>
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, false_and, or_false, false_or]
        at hp' ⊢ <;>
      first
        | exact hp'.2
        | (exfalso; omega)

include hN hM hq hr hs in
/-- A step within the set at a twin point has a companion. -/
theorem twin_orthogonal (h2 : (2 : k) ≠ 0) : ∀ μ ∈ orthogonalLabels N M, ∀ s ∈ steps μ,
    Param.target μ s ∈ orthogonalLabels N M → P.IsTwin (P.node μ s) →
      ¬Param.IsSimple (steps μ) (P.node μ) s := by
  intro μ hμ s hs' hS hT hsimple
  rw [node_orthogonal hN hM hq hr] at hT
  have hd := dvd_of_isTwin_content hN hM hq hr hs h2 hT
  obtain ⟨h1, h2'⟩ := mem_orthogonalLabels_iff.1 hμ
  have := rowLen_add_colLen_le hN hM hμ
  have := μ.colLen_anti 0 1 (Nat.zero_le 1)
  have := μ.rowLen_anti 0 1 (Nat.zero_le 1)
  have hp : (N = 2 * μ.colLen 0 ∧ μ.colLen 1 < μ.colLen 0 ∧
      (s = Sum.inl (μ.colLen 0) ∨ s = Sum.inr (μ.colLen 0 - 1))) ∨
      (M = 2 * μ.rowLen 0 ∧ μ.rowLen 1 < μ.rowLen 0 ∧ (s = Sum.inl 0 ∨ s = Sum.inr 0)) := by
    rcases s with i | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false,
        false_or] at hd ⊢
    · obtain ⟨g1, g2⟩ := bounds_of_addRow_mem hs' hS
      have := addContent_column_cases hs'
      have := addContent_row_cases hs'
      rcases hd with hd | hd <;>
        rcases eq_of_dvd_of_lt hd (by omega) (by omega) with e | e | e <;> omega
    · have := remContent_column_cases hs'
      have := remContent_row_cases hs'
      rcases hd with hd | hd <;>
        rcases eq_of_dvd_of_lt hd (by omega) (by omega) with e | e | e <;> omega
  rcases hp with ⟨hA, hlt, hp⟩ | ⟨ha, hlt, hp⟩
  · obtain ⟨m1, m2, e1, e2⟩ := mem_steps_colPair hN hM hq hr hA hlt
    rcases hp with rfl | rfl
    · exact Sum.inr_ne_inl (hsimple _ m2 (e2.trans e1.symm))
    · exact Sum.inl_ne_inr (hsimple _ m1 (e1.trans e2.symm))
  · obtain ⟨m1, m2, e1, e2⟩ := mem_steps_rowPair hN hM hq hr ha hlt
    rcases hp with rfl | rfl
    · exact Sum.inr_ne_inl (hsimple _ m2 (e2.trans e1.symm))
    · exact Sum.inl_ne_inr (hsimple _ m1 (e1.trans e2.symm))

include hN hM hq hr hs in
/-- Steps inside the label set are separated or meet a twin point. -/
theorem self_or_apart_orthogonal : ∀ μ ∈ orthogonalLabels N M, ∀ i ∈ addRows μ,
    addRow μ i ∈ orthogonalLabels N M →
    P.conj (P.content (addContent μ i)) = P.content (addContent μ i) ∨
      ((∀ s ∈ steps μ, P.node μ s ≠ P.conj (P.content (addContent μ i))) ∧
        P.conj (P.content (addContent μ i)) ≠ P.right (P.content (addContent μ i)) ∧
        P.conj (P.content (addContent μ i)) ≠ P.below (P.content (addContent μ i))) ∨
      (P.IsTwin (P.content (addContent μ i)) ∧
        ∀ s ∈ steps (addRow μ i), P.node (addRow μ i) s ≠ P.content (addContent μ i)) ∨
      (P.IsTwin (P.conj (P.content (addContent μ i))) ∧
        ∀ s ∈ steps μ, P.node μ s ≠ P.conj (P.content (addContent μ i))) := by
  intro μ hμ i hi hν
  have hcc : ∀ {b}, P.content (1 - N - addContent μ i) = P.content b ↔ _ := fun {b} =>
    Param.content_eq_content_iff (a := 1 - N - addContent μ i) (b := b) (by omega) hq
  obtain ⟨h1, h2⟩ := mem_orthogonalLabels_iff.1 hμ
  obtain ⟨g1, g2⟩ := bounds_of_addRow_mem hi hν
  have := rowLen_add_colLen_le hN hM hμ
  have := μ.colLen_anti 0 1 (Nat.zero_le 1)
  have := μ.rowLen_anti 0 1 (Nat.zero_le 1)
  have hc := addContent_column_cases hi
  have hc' := addContent_row_cases hi
  set ν := addRow μ i with hνdef
  set c := addContent μ i with hcdef
  rw [conj_content_orthogonal hN hM hq hr]
  by_cases hself : ((N + M - 2 : ℕ) : ℤ) ∣ 2 * c + N - 1
  · exact Or.inl (hcc.2 (by
      rw [show 1 - (N : ℤ) - c - c = -(2 * c + N - 1) by omega]
      exact (Int.dvd_neg).2 hself))
  -- no step at the conjugate point
  have hm : ∀ s ∈ steps μ, P.node μ s ≠ P.content (1 - N - c) := by
    intro s hs' e
    rw [node_orthogonal hN hM hq hr,
      Param.content_eq_content_iff (by omega : 2 ≤ N + M - 2) hq] at e
    rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e
    · by_cases hji : j = i
      · subst hji
        exact hself (by convert e using 1; omega)
      have := addContent_column_cases hs'
      have := addContent_row_cases hs'
      have := rowLen_le_iff (μ := μ) (i := 0) (j := 0)
      rcases eq_of_dvd_of_lt e (by omega) (by omega) with e | e | e <;> omega
    · have := addContent_ne_remContent hi hs'
      have := remContent_column_cases hs'
      have := remContent_row_cases hs'
      rcases eq_of_dvd_of_lt e (by omega) (by omega) with e | e | e <;> omega
  -- no step of the larger diagram at a twin point
  have hν' : (2 * c + N = 0 ∨ 2 * c = M) → ∀ s ∈ steps ν, P.node ν s ≠ P.content c := by
    intro htw s hs' e
    rw [node_orthogonal hN hM hq hr,
      Param.content_eq_content_iff (by omega : 2 ≤ N + M - 2) hq] at e
    have hri : i ∈ remRows ν := mem_remRows_addRow hi
    have hrc : remContent ν i = c := remContent_addRow hi
    obtain ⟨k1, k2⟩ := mem_orthogonalLabels_iff.1 hν
    have := rowLen_add_colLen_le hN hM hν
    have := ν.colLen_anti 0 1 (Nat.zero_le 1)
    have := ν.rowLen_anti 0 1 (Nat.zero_le 1)
    have := remContent_column_cases hri
    have := remContent_row_cases hri
    rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e
    · have := addContent_ne_remContent hs' hri
      have := addContent_column_cases hs'
      have := addContent_row_cases hs'
      rcases eq_of_dvd_of_lt e (by omega) (by omega) with e | e | e <;> omega
    · have := remContent_column_cases hs'
      have := remContent_row_cases hs'
      rcases eq_of_dvd_of_lt e (by omega) (by omega) with e | e | e <;> omega
  refine Or.inr ?_
  by_cases hr1 : 2 * c + N = 0
  · exact Or.inr (Or.inl ⟨isTwin_content_right hN hM hq hr hr1, hν' (Or.inl hr1)⟩)
  by_cases hl1 : 2 * c = M
  · exact Or.inr (Or.inl ⟨isTwin_content_left hN hM hq hr hs hl1, hν' (Or.inr hl1)⟩)
  by_cases hr2 : 2 * c = 2 - (N : ℤ)
  · exact Or.inr (Or.inr ⟨isTwin_content_right hN hM hq hr (by omega), hm⟩)
  by_cases hl2 : 2 * c = (M : ℤ) - 2
  · refine Or.inr (Or.inr ⟨?_, hm⟩)
    rw [(Param.content_eq_content_iff (by omega) hq).2 (show ((N + M - 2 : ℕ) : ℤ) ∣
      1 - N - c - (c + 1) from ⟨-1, by omega⟩)]
    exact isTwin_content_left hN hM hq hr hs (by omega)
  refine Or.inl ⟨hm, fun e => ?_, fun e => ?_⟩
  · rw [← P.content_add_one, hcc] at e
    rcases eq_of_dvd_of_lt e (by omega) (by omega) with e | e | e <;> omega
  · rw [← P.content_sub_one, hcc] at e
    rcases eq_of_dvd_of_lt e (by omega) (by omega) with e | e | e <;> omega

/-- The orthogonal label set is closed downwards. -/
theorem lower_orthogonal : ∀ μ ∈ orthogonalLabels N M, ∀ ν ≤ μ, ν ∈ orthogonalLabels N M :=
  fun _ hμ _ hν => ⟨(Nat.add_le_add (colLen_mono hν 0) (colLen_mono hν 1)).trans hμ.1,
    (Nat.add_le_add (rowLen_mono hν 0) (rowLen_mono hν 1)).trans hμ.2⟩

include hN hM hq in
/-- Nearby contents inside a label are separated by their nodes. -/
theorem content_eq_orthogonal : ∀ μ ∈ orthogonalLabels N M, ∀ x ∈ μ, ∀ y ∈ μ, ∀ e : ℤ,
    e.natAbs ≤ 1 → P.content (cellContent x + e) = P.content (cellContent y) →
      cellContent x + e = cellContent y := by
  intro μ hμ x hx y hy e he h
  have := rowLen_add_colLen_le hN hM hμ
  have := cellContent_bounds hx le_rfl le_rfl
  have := cellContent_bounds hy le_rfl le_rfl
  exact Param.eq_of_content_eq hq h (abs_lt.2 ⟨by omega, by omega⟩)

include hN hM hq hr hs in
/-- **The orthogonal fusion label set is regular inside.** -/
theorem isRegularInside_orthogonalLabels (h2 : (2 : k) ≠ 0) :
    P.IsRegularInside (orthogonalLabels N M) where
  bot_mem := by
    rw [mem_orthogonalLabels_iff, YoungDiagram.colLen_bot, YoungDiagram.colLen_bot,
      YoungDiagram.rowLen_bot, YoungDiagram.rowLen_bot]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  lower := lower_orthogonal
  node_eq := node_eq_orthogonal hN hM hq hr hs
  twin := twin_orthogonal hN hM hq hr hs h2
  self_or_apart := self_or_apart_orthogonal hN hM hq hr hs
  content_eq := content_eq_orthogonal hN hM hq

end

end TubaWenzl
