import Canon.Lemmas.Greene.StandardPairing
import Canon.Lemmas.Links3.Proofs.Changemaker.JustRight
import Canon.Lemmas.Links3.Proofs.Changemaker.TightExpansion
import Canon.Published3.Changemaker.TightStructure

/-!
# Standard bases with a tight vector

The proofs describe the standard bases of a changemaker `σ` with a tight vector `v_t` by `t` and the
supports `Greene.Gappy.supports σ` of the other vectors. Each family in their list is the official
one.

## Main results

* `Published3.Links.TightStructure.isEightShape_iff`: a tight vector at the end.
* `Published3.Links.TightStructure.isExpandedShape_iff`: the forms built by expansions.
* `Published3.Links.TightStructure.isBreakableShape₁_iff`, `isBreakableShape₂_iff` and
  `isBreakableShape₃_iff`: the breakable forms.
* `Published3.Links.TightStructure.isTightShape_iff`: the whole list.
-/

open Finset Matrix Greene.Tight
open Greene.Gappy (supports)

namespace Published3.Links.TightStructure

open Changemaker

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The support of a vector of the standard basis is the set of smaller coins. -/
theorem supports_eq_map (j : Fin (n + 1)) :
    supports σ j = (changeSet σ j).map Fin.valEmbedding := by
  rw [supports, dif_pos j.2, StandardBasis.maxSet_eq]

/-- The vectors with an interval as support. -/
theorem standardVector_eq_runVector_iff (h : IsChangemaker σ) {k j : Fin (n + 1)} (hk : k < j) :
    standardVector σ j = runVector k j ↔ supports σ j = Ico (k : ℕ) j := by
  have hj : j ≠ 0 := Fin.ne_zero_of_lt hk
  rw [supports_eq_map, ← Fin.map_valEmbedding_Ico, map_inj]
  constructor
  · intro e
    have ht : ¬ IsTight σ j := fun ht => by
      have h0 := congrFun e 0
      rw [standardVector, if_pos ht, runVector_apply, if_neg hj.symm] at h0
      simp [Finset.sum_apply, Pi.single_apply, hj.symm] at h0
      split_ifs at h0 <;> omega
    rw [standardVector, if_neg ht, runVector, add_right_inj] at e
    ext i
    have hi := congrFun e i
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq] at hi
    split_ifs at hi <;> simp_all
  · intro e
    rw [standardVector, if_neg (JustRight.not_isTight_of_nonempty h (e ▸ ⟨k, by simpa⟩)), e,
      runVector]

/-- The vectors of norm two. -/
theorem norm_eq_two_iff (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) :
    standardVector σ j ⬝ᵥ standardVector σ j = 2 ↔ supports σ j = {(j : ℕ) - 1} := by
  have hj' := Fin.val_ne_zero_iff.2 hj
  let k : Fin (n + 1) := ⟨j - 1, by omega⟩
  have hk : k < j := Fin.lt_def.2 (by simp only [k]; omega)
  have hk' : ({(j : ℕ) - 1} : Finset ℕ) = Ico (k : ℕ) j := by
    ext i
    simp only [mem_singleton, mem_Ico, k]
    omega
  constructor
  · intro e
    rw [← StandardBasis.standardVector_eq hj] at e
    have ht : ¬ Greene.IsTightAt σ j := fun ht => by
      rw [Greene.IsChangemaker.dotProduct_self_of_isTightAt hj ht] at e
      omega
    rw [Greene.IsChangemaker.dotProduct_self_of_not_isTightAt ht] at e
    have h1 := (StandardBasis.isChangemaker_iff.2 h).mem_maxSet_of_succ (i := k) (j := j)
      (by simp only [k]; omega) ht
    have h2 : #(Greene.maxSet σ j) = 1 := by omega
    obtain ⟨a, ha⟩ := card_eq_one.1 h2
    rw [ha, mem_singleton] at h1
    rw [supports_eq_map, ← StandardBasis.maxSet_eq, ha, map_singleton, ← h1]
    rfl
  · intro e
    rw [(standardVector_eq_runVector_iff h hk).2 (e.trans hk'), runVector_dotProduct_self hk]
    simp only [k]
    omega

/-- After `h` all vectors have norm two, except for one vector `v_m` up to truncation. -/
theorem hasTail_iff {supp : ℕ → Finset ℕ} {k h : ℕ} :
    HasTail supp n k h ↔
      ∃ m, h < m ∧ ∀ i, h < i → i ≤ n → supp i = if i = m then Ico k m else {i - 1} := by
  constructor
  · rintro ⟨m, hm⟩
    by_cases hc : h < m ∧ m ≤ n ∧ supp m ≠ {m - 1}
    · refine ⟨m, hc.1, fun i hi hin => ?_⟩
      split_ifs with him
      · subst him
        exact ((hm i hi hin).resolve_left hc.2.2).2
      · exact (hm i hi hin).resolve_right fun h => him h.1
    · refine ⟨max n h + 1, by omega, fun i hi hin => ?_⟩
      rw [if_neg (by omega)]
      by_contra hne
      obtain ⟨rfl, -⟩ := (hm i hi hin).resolve_left hne
      exact hc ⟨hi, hin, hne⟩
  · rintro ⟨m, -, hs⟩
    refine ⟨m, fun i hi hin => ?_⟩
    have hsi := hs i hi hin
    split_ifs at hsi with him
    · exact .inr ⟨him, him ▸ hsi⟩
    · exact .inl hsi

variable (h : IsChangemaker σ) {t : Fin (n + 1)} (h0 : t ≠ 0) (ht : IsTight σ t)
include h h0 ht

/-- The standard bases with given supports. -/
theorem hasChangeSets_iff {s : ℕ} {A : ℕ → Finset ℕ} (hA : ∀ j, (A j).Nonempty) :
    HasChangeSets σ s A ↔
      (t : ℕ) = s ∧ ∀ j, 1 ≤ j → j ≤ n → j ≠ s → supports σ j = A j := by
  constructor
  · intro hs
    refine ⟨by_contra fun hts => ?_, fun j hj hjn hjs => ?_⟩
    · have h1 := hs t h0
      rw [if_neg hts] at h1
      exact h1.1 ht
    · have h1 := hs ⟨j, by omega⟩ (Fin.val_ne_zero_iff.1 (by simp only; omega))
      rw [if_neg hjs, ← supports_eq_map] at h1
      exact h1.2
  · rintro ⟨hts, hs⟩ j hj
    split_ifs with hjs
    · rwa [show j = t from Fin.ext (hjs.trans hts.symm)]
    · have h1 := hs j (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hj)) (by omega) hjs
      rw [supports_eq_map] at h1
      exact ⟨JustRight.not_isTight_of_nonempty h (map_nonempty.1 (h1 ▸ hA j)), h1⟩

/-- **The first family of breakable forms.** For a changemaker `σ` with the tight index `t`, the
supports have the first breakable shape of the proofs exactly when the standard basis has the first
breakable form. -/
theorem isBreakableShape₁_iff :
    IsBreakableShape₁ (supports σ) t n ↔ IsTightBreakableForm₁ σ := by
  have h₁ {m : ℕ} (hm : 4 ≤ m) := hasChangeSets_iff h h0 ht (s := 1) (A := fun
    | 2 => {0, 1}
    | 3 => {0, 2}
    | j => if j = m then Ico 2 m else {j - 1}) fun j => by
      split <;> try split_ifs
      all_goals simp
      omega
  have h₂ {m : ℕ} (hm : 5 ≤ m) := hasChangeSets_iff h h0 ht (s := 1) (A := fun
    | 2 => {0, 1}
    | 3 => {0, 2}
    | 4 => {0, 3}
    | j => if j = m then Ico 2 m else {j - 1}) fun j => by
      split <;> try split_ifs
      all_goals simp
      omega
  constructor
  · rintro ⟨ht1, hn, h2, h3, hT | ⟨hn4, h4, hT⟩⟩ <;> obtain ⟨m, hm, hs⟩ := hasTail_iff.1 hT
    · refine ⟨hn, m, .inl ⟨hm, (h₁ hm).2 ⟨ht1, fun j hj hjn hj1 => ?_⟩⟩⟩
      match j with
      | 2 => exact h2
      | 3 => exact h3
      | j + 4 => exact hs _ (by omega) hjn
    · refine ⟨hn, m, .inr ⟨hm, (h₂ hm).2 ⟨ht1, fun j hj hjn hj1 => ?_⟩⟩⟩
      match j with
      | 2 => exact h2
      | 3 => exact h3
      | 4 => exact h4
      | j + 5 => exact hs _ (by omega) hjn
  · rintro ⟨hn, m, ⟨hm, hs⟩ | ⟨hm, hs⟩⟩
    · obtain ⟨ht1, hs⟩ := (h₁ hm).1 hs
      refine ⟨ht1, hn, hs 2 (by omega) (by omega) (by omega), hs 3 (by omega) hn (by omega),
        .inl (hasTail_iff.2 ⟨m, hm, fun i hi hin => ?_⟩)⟩
      match i with
      | i + 4 => exact hs (i + 4) (by omega) hin (by omega)
    · obtain ⟨ht1, hs⟩ := (h₂ hm).1 hs
      refine ⟨ht1, hn, hs 2 (by omega) (by omega) (by omega), hs 3 (by omega) hn (by omega), ?_⟩
      by_cases hn4 : 4 ≤ n
      · refine .inr ⟨hn4, hs 4 (by omega) hn4 (by omega),
          hasTail_iff.2 ⟨m, hm, fun i hi hin => ?_⟩⟩
        match i with
        | i + 5 => exact hs (i + 5) (by omega) hin (by omega)
      · exact .inl ⟨0, fun i hi hin => by omega⟩

/-- **The second family of breakable forms.** The second breakable shape of the proofs is the second
breakable form. -/
theorem isBreakableShape₂_iff :
    IsBreakableShape₂ (supports σ) t n ↔ IsTightBreakableForm₂ σ := by
  have h₁ {m : ℕ} (hm : 5 ≤ m) := hasChangeSets_iff h h0 ht (s := 1) (A := fun
    | 2 => {1}
    | 3 => {0, 2}
    | 4 => {0, 3}
    | j => if j = m then Ico 2 m else {j - 1}) fun j => by
      split <;> try split_ifs
      all_goals simp
      omega
  have h₂ {s m k : ℕ} (hs : 2 ≤ s) (hm : s + 1 < m) (hk : k ∈ ({s, s - 1} : Finset ℕ)) :=
    hasChangeSets_iff h h0 ht (s := 1) (A := fun j =>
      if j = s then Ico 1 s else if j = s + 1 then {0, s} else if j = m then Ico k m else {j - 1})
      fun j => by
        rw [mem_insert, mem_singleton] at hk
        split_ifs <;> simp <;> omega
  constructor
  · rintro ⟨s, ht1, hs2, hsn, hb, hs, hs', hT⟩
    have key {k m : ℕ} (hk : k ∈ ({s, s - 1} : Finset ℕ)) (hm : s + 1 < m)
        (hT : ∀ i, s + 1 < i → i ≤ n → supports σ i = if i = m then Ico k m else {i - 1}) :
        IsTightBreakableForm₂ σ := by
      refine ⟨s, hs2, hsn, m, .inr ⟨hm, k, hk, (h₂ hs2 hm hk).2 ⟨ht1, fun j hj hjn hj1 => ?_⟩⟩⟩
      split_ifs with h1 h2 h3
      · rw [h1, hs]
      · rw [h2, hs']
      · rw [hT j (by omega) hjn, if_pos h3]
      · obtain hjs | hjs := lt_or_gt_of_ne h1
        · exact hb j (by omega) hjs
        · rw [hT j (by omega) hjn, if_neg h3]
    obtain hT | hT | ⟨rfl, hn4, h4, hT⟩ := hT <;> obtain ⟨m, hm, hT⟩ := hasTail_iff.1 hT
    · exact key (by simp) hm hT
    · exact key (by simp) hm hT
    · refine ⟨2, le_rfl, hsn, m, .inl ⟨rfl, hm, (h₁ hm).2 ⟨ht1, fun j hj hjn hj1 => ?_⟩⟩⟩
      match j with
      | 2 => exact hs
      | 3 => exact hs'
      | 4 => exact h4
      | j + 5 => exact hT _ (by omega) hjn
  · rintro ⟨s, hs2, hsn, m, ⟨rfl, hm, hs⟩ | ⟨hm, k, hk, hs⟩⟩
    · obtain ⟨ht1, hs⟩ := (h₁ hm).1 hs
      refine ⟨2, ht1, le_rfl, hsn, fun i hi hi2 => by omega, hs 2 (by omega) (by omega) (by omega),
        hs 3 (by omega) hsn (by omega), ?_⟩
      by_cases hn4 : 4 ≤ n
      · refine .inr (.inr ⟨rfl, hn4, hs 4 (by omega) hn4 (by omega),
          hasTail_iff.2 ⟨m, hm, fun i hi hin => ?_⟩⟩)
        match i with
        | i + 5 => exact hs (i + 5) (by omega) hin (by omega)
      · exact .inl ⟨0, fun i hi hin => by omega⟩
    · obtain ⟨ht1, hs⟩ := (h₂ hs2 hm hk).1 hs
      have hT : HasTail (supports σ) n k (s + 1) := hasTail_iff.2 ⟨m, hm, fun i hi hin => by
        rw [hs i (by omega) hin (by omega), if_neg (by omega), if_neg (by omega)]⟩
      refine ⟨s, ht1, hs2, hsn, fun i hi his => ?_, ?_, ?_, ?_⟩
      · rw [hs i (by omega) (by omega) (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
      · rw [hs s (by omega) (by omega) (by omega), if_pos rfl]
      · rw [hs (s + 1) (by omega) (by omega) (by omega), if_neg (by omega), if_pos rfl]
      · rw [mem_insert, mem_singleton] at hk
        obtain rfl | rfl := hk
        exacts [.inl hT, .inr (.inl hT)]

/-- **The third family of breakable forms.** The third breakable shape of the proofs is the third
breakable form. -/
theorem isBreakableShape₃_iff :
    IsBreakableShape₃ (supports σ) t n ↔ IsTightBreakableForm₃ σ := by
  have h₁ {s m k : ℕ} (hm : s + 4 ≤ m) (hk : k ∈ ({s, s - 1} : Finset ℕ)) :=
    hasChangeSets_iff h h0 ht (s := s) (A := fun j =>
      if j = s + 1 then Ico k (s + 1) else if j = s + 2 then insert (s + 1) (range s)
      else if j = s + 3 then {s - 1, s + 2} else if j = m then Ico (s + 1) m else {j - 1})
      fun j => by
        rw [mem_insert, mem_singleton] at hk
        split_ifs <;> simp <;> omega
  have h₂ {s m k : ℕ} (hm : s + 3 ≤ m) (hk : k ∈ ({s, s - 1} : Finset ℕ)) :=
    hasChangeSets_iff h h0 ht (s := s) (A := fun j =>
      if j = s + 1 then Ico k (s + 1) else if j = s + 2 then insert (s + 1) (range s)
      else if j = m then Ico (s + 1) m else {j - 1})
      fun j => by
        rw [mem_insert, mem_singleton] at hk
        split_ifs <;> simp <;> omega
  have h₃ {s : ℕ} (hs : 2 ≤ s) (A : Finset ℕ) :
      A = {s} ∨ A = {s - 1, s} ↔ ∃ k ∈ ({s, s - 1} : Finset ℕ), A = Ico k (s + 1) := by
    have e : ({s - 1, s} : Finset ℕ) = Ico (s - 1) (s + 1) := by
      ext i
      simp only [mem_insert, mem_singleton, mem_Ico]
      omega
    simp [e]
  constructor
  · rintro ⟨ht2, htn, hb, h1, h2, hT⟩
    obtain ⟨k, hk, h1⟩ := (h₃ ht2 _).1 h1
    obtain hT | ⟨hn3, h3, hT⟩ := hT <;> obtain ⟨m, hm, hT⟩ := hasTail_iff.1 hT
    · refine ⟨t, ht2, htn, k, hk, m, .inr ⟨hm, (h₂ hm hk).2 ⟨rfl, fun j hj hjn hjt => ?_⟩⟩⟩
      split_ifs with e1 e2 e3
      · rw [e1, h1]
      · rw [e2, h2]
      · rw [hT j (by omega) hjn, if_pos e3]
      · obtain hlt | hlt := lt_or_gt_of_ne hjt
        · exact hb j hj hlt
        · rw [hT j (by omega) hjn, if_neg e3]
    · refine ⟨t, ht2, htn, k, hk, m, .inl ⟨hm, (h₁ hm hk).2 ⟨rfl, fun j hj hjn hjt => ?_⟩⟩⟩
      split_ifs with e1 e2 e3 e4
      · rw [e1, h1]
      · rw [e2, h2]
      · rw [e3, h3]
      · rw [hT j (by omega) hjn, if_pos e4]
      · obtain hlt | hlt := lt_or_gt_of_ne hjt
        · exact hb j hj hlt
        · rw [hT j (by omega) hjn, if_neg e4]
  · rintro ⟨s, hs2, hsn, k, hk, m, ⟨hm, hs⟩ | ⟨hm, hs⟩⟩
    · obtain ⟨rfl, hs⟩ := (h₁ hm hk).1 hs
      refine ⟨hs2, hsn, fun i hi hit => ?_, (h₃ hs2 _).2 ⟨k, hk, ?_⟩, ?_, ?_⟩
      · rw [hs i hi (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
      · rw [hs (t + 1) (by omega) (by omega) (by omega), if_pos rfl]
      · rw [hs (t + 2) (by omega) (by omega) (by omega), if_neg (by omega), if_pos rfl]
      · by_cases hn3 : (t : ℕ) + 3 ≤ n
        · refine .inr ⟨hn3, ?_, hasTail_iff.2 ⟨m, hm, fun i hi hin => ?_⟩⟩
          · rw [hs (t + 3) (by omega) (by omega) (by omega), if_neg (by omega), if_neg (by omega),
              if_pos rfl]
          · rw [hs i (by omega) hin (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega)]
        · exact .inl ⟨0, fun i hi hin => by omega⟩
    · obtain ⟨rfl, hs⟩ := (h₂ hm hk).1 hs
      refine ⟨hs2, hsn, fun i hi hit => ?_, (h₃ hs2 _).2 ⟨k, hk, ?_⟩, ?_,
        .inl (hasTail_iff.2 ⟨m, hm, fun i hi hin => ?_⟩)⟩
      · rw [hs i hi (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [hs (t + 1) (by omega) (by omega) (by omega), if_pos rfl]
      · rw [hs (t + 2) (by omega) (by omega) (by omega), if_neg (by omega), if_pos rfl]
      · rw [hs i (by omega) hin (by omega), if_neg (by omega), if_neg (by omega)]

omit h0 ht in
/-- A vector of norm two is an expansion of the vectors before it. -/
theorem isExpansionAt_of_norm_eq_two {j : Fin (n + 1)} (hj : j ≠ 0)
    (h2 : standardVector σ j ⬝ᵥ standardVector σ j = 2) : IsExpansionAt σ j := by
  have hj' := Fin.val_ne_zero_iff.2 hj
  let k : Fin (n + 1) := ⟨j - 1, by omega⟩
  have hk : k < j := Fin.lt_def.2 (by simp only [k]; omega)
  refine ⟨k, hk, (standardVector_eq_runVector_iff h hk).2 ?_, fun i hi hki => ?_,
    fun _ i hi hki => ?_⟩
  · rw [(norm_eq_two_iff h hj).1 h2]
    ext i
    simp only [mem_singleton, mem_Ico, k]
    omega
  all_goals
    have : (i : ℕ) < j := hi
    simp only [k] at hki
    omega

omit h0 ht in
/-- A vector with an interval as support is not tight. -/
theorem not_isTight_of_eq_runVector {k j : Fin (n + 1)} (hk : k < j)
    (e : standardVector σ j = runVector k j) : ¬ IsTight σ j := by
  rw [standardVector_eq_runVector_iff h hk, supports_eq_map] at e
  have hne : ((changeSet σ j).map Fin.valEmbedding).Nonempty := by
    rw [e]
    exact nonempty_Ico.2 hk
  exact JustRight.not_isTight_of_nonempty h (map_nonempty.1 hne)

omit h in
/-- The tight vector does not have norm two. -/
theorem norm_ne_two : standardVector σ t ⬝ᵥ standardVector σ t ≠ 2 := by
  rw [← StandardBasis.standardVector_eq h0,
    Greene.IsChangemaker.dotProduct_self_of_isTightAt h0 ht]
  omega

section Low

variable {low : ℕ → ℕ} (hJ : JustRightExcept (supports σ) low t n)
include hJ

omit h0 ht in
/-- The vectors other than the tight one. -/
theorem exists_eq_runVector (j : Fin (n + 1)) (hj : j ≠ 0) (hjt : j ≠ t) :
    ∃ k < j, (k : ℕ) = low j ∧ standardVector σ j = runVector k j := by
  have h1 := hJ j (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hj)) (by omega)
    (Fin.val_ne_iff.2 hjt)
  exact ⟨⟨low j, by omega⟩, h1.1, rfl, (standardVector_eq_runVector_iff h h1.1).2 h1.2⟩

omit h0 ht in
/-- The norms of the vectors other than the tight one. -/
theorem norm_eq {j : Fin (n + 1)} (hj : j ≠ 0) (hjt : j ≠ t) :
    low j < j ∧ standardVector σ j ⬝ᵥ standardVector σ j = (j : ℤ) - low j + 1 := by
  obtain ⟨k, hk, hkl, e⟩ := exists_eq_runVector h hJ j hj hjt
  rw [e, runVector_dotProduct_self hk, ← hkl]
  exact ⟨hk, rfl⟩

omit h0 ht in
/-- The expansions before the tight vector. -/
theorem isExpansionAt_iff {j : Fin (n + 1)} (hj : j ≠ 0) (hjt : j < t) :
    IsExpansionAt σ j ↔ low j + 1 = j ∨ ((low j = 0 ∨ Greene.JustRight.Big low (low j + 1)) ∧
      ∀ i, low j + 1 < i → i < j → low i + 1 = i) := by
  have hjt' : (j : ℕ) < t := hjt
  have hn (i : Fin (n + 1)) (hi : 1 ≤ (i : ℕ)) (hij : (i : ℕ) < j) :=
    norm_eq h hJ (Fin.val_ne_zero_iff.1 (by omega)) ((Fin.lt_def.2 hij).trans hjt).ne
  obtain ⟨k, hk, hkl, e⟩ := exists_eq_runVector h hJ j hj hjt.ne
  have hk' : (k : ℕ) < j := hk
  constructor
  · rintro ⟨k', hk₁, e', h1, h2⟩
    obtain rfl := (runVector_inj hk hk₁).1 (e.symm.trans e')
    refine or_iff_not_imp_left.2 fun hne =>
      ⟨or_iff_not_imp_left.2 fun hl => ?_, fun i hi hij => ?_⟩
    · have h3 := h2 (Fin.val_ne_zero_iff.1 (by omega)) ⟨low j + 1, by omega⟩
        (Fin.lt_def.2 (by simp only; omega)) (by simp only; omega)
      have h4 := hn ⟨low j + 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      simp only at h4
      simp only [Greene.JustRight.Big]
      omega
    · have h3 := h1 ⟨i, by omega⟩ (Fin.lt_def.2 hij) (by simp only; omega)
      have h4 := hn ⟨i, by omega⟩ (by simp only; omega) hij
      simp only at h4
      omega
  · intro h1
    refine ⟨k, hk, e, fun i hi hki => ?_, fun hk0 i hi hki => ?_⟩
    · have hi' : (i : ℕ) < j := hi
      have h4 := hn i (by omega) hi
      have h5 := (h1.resolve_left (by omega)).2 i (by omega) hi
      omega
    · have hi' : (i : ℕ) < j := hi
      have hk0' := Fin.val_ne_zero_iff.2 hk0
      have h4 := hn i (by omega) hi
      have h5 := (h1.resolve_left (by omega)).1.resolve_left (by omega)
      rw [← hkl, ← hki] at h5
      simp only [Greene.JustRight.Big] at h5
      omega

end Low

/-- **The forms built by expansions.** The expanded shape of the proofs, in which `v_2` and its
successors of norm two may be followed by one vector `-e_s + e_{s-1} + ⋯ + e_1` if `t = 1`, is the
official form built by expansions. -/
theorem isExpandedShape_iff : IsExpandedShape (supports σ) t n ↔ IsTightExpandedForm σ := by
  constructor
  · rintro ⟨low, hb, hexp, hJ⟩
    have step (j : Fin (n + 1)) (hj : t < j) :=
      (TightExpansion.isTightExpansion_iff ht (Fin.pos_of_ne_zero h0) hb
        (exists_eq_runVector h hJ) hj).1
        (hexp j hj (by omega))
    refine ⟨t, h0, ht, fun i hi hit => ?_, ?_⟩
    · have h1 := norm_eq h hJ hi hit.ne
      have h2 := hb i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hi)) hit
      omega
    by_cases hall : ∀ j > t, IsExpansionAt σ j
    · exact .inr hall
    push Not at hall
    obtain ⟨s, hs, hne⟩ := hall
    obtain ⟨ht1, hv, hn⟩ := (step s hs).resolve_left hne
    have ht1' : t = 1 := Fin.ext (by rw [ht1, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
    left
    rw [← ht1']
    exact ⟨rfl, s, hs, hn, .inr hv, fun m hm => (step m (hs.trans hm)).resolve_right
      fun h1 => hne (isExpansionAt_of_norm_eq_two h (Fin.ne_zero_of_lt hs) (h1.2.2 s hs hm))⟩
  · rintro ⟨s, hs0, hs, hb, hc⟩
    have step (j : Fin (n + 1)) (hj : s < j) : IsExpansionAt σ j ∨
        ((s : ℕ) = 1 ∧ standardVector σ j = runVector s j ∧
          ∀ i, s < i → i < j → standardVector σ i ⬝ᵥ standardVector σ i = 2) := by
      obtain ⟨rfl, m, -, hn, hv, hm⟩ | hc := hc
      · obtain hjm | rfl | hjm := lt_trichotomy j m
        · exact .inl (isExpansionAt_of_norm_eq_two h (Fin.ne_zero_of_lt hj) (hn j hj hjm))
        · have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by
            have : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 (Fin.ne_zero_of_lt hj)
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          obtain hv | hv := hv
          · exact .inl ⟨0, Fin.pos_of_ne_zero (Fin.ne_zero_of_lt hj), hv,
              fun i hi h1i => hn i (Fin.lt_def.2 (h1.trans_lt (by simpa using h1i))) hi,
              fun h => absurd rfl h⟩
          · exact .inr ⟨h1, hv, hn⟩
        · exact .inl (hm j hjm)
      · exact .inl (hc j hj)
    obtain rfl : s = t := by
      obtain hlt | heq | hgt := lt_trichotomy t s
      · exact absurd (hb t h0 hlt) (norm_ne_two h0 ht)
      · exact heq.symm
      · obtain ⟨k, hk, e, -⟩ | ⟨-, e, -⟩ := step t hgt
        exacts [absurd ht (not_isTight_of_eq_runVector h hk e),
          absurd ht (not_isTight_of_eq_runVector h hgt e)]
    have hright (j : Fin (n + 1)) (hj : j ≠ 0) (hjs : (j : ℕ) ≠ s) : IsJustRight σ j := by
      obtain ⟨k, hk, e⟩ : ∃ k < j, standardVector σ j = runVector k j := by
        obtain hlt | hlt := lt_or_gt_of_ne (Fin.val_ne_iff.1 hjs)
        · obtain ⟨k, hk, e, -⟩ := isExpansionAt_of_norm_eq_two h hj (hb j hj hlt)
          exact ⟨k, hk, e⟩
        · obtain ⟨k, hk, e, -⟩ | ⟨-, e, -⟩ := step j hlt
          exacts [⟨k, hk, e⟩, ⟨s, hlt, e⟩]
      exact (JustRight.isJustRight_iff h hj).2
        ⟨k, hk, (standardVector_eq_runVector_iff h hk).1 e⟩
    obtain ⟨low, hJ⟩ := (JustRight.exists_justRightExcept_iff h s).2 hright
    have hb' : Greene.JustRight.SmallBelow low s := fun i hi his => by
      have hi0 : (⟨i, by omega⟩ : Fin (n + 1)) ≠ 0 := Fin.val_ne_zero_iff.1 (by simp only; omega)
      have h1 := norm_eq h hJ hi0 (Fin.ne_of_lt his)
      have h2 := hb _ hi0 his
      simp only at h1
      omega
    refine ⟨low, hb', fun j hj hjn => ?_, hJ⟩
    exact (TightExpansion.isTightExpansion_iff ht (Fin.pos_of_ne_zero h0) hb'
      (exists_eq_runVector h hJ) (j := ⟨j, by omega⟩) hj).2 (step ⟨j, by omega⟩ hj)

/-- **The forms with a tight vector at the end.** The shape of the proofs with a vector of norm at
least three below the tight index is the official form with a tight vector at the end. -/
theorem isEightShape_iff : IsEightShape (supports σ) t n ↔ IsTightLastForm σ := by
  constructor
  · rintro ⟨low, s, hs2, hst, hnt, hb, hs0, hexp, hJ⟩
    obtain rfl : t = Fin.last n := Fin.ext hnt.symm
    rw [Fin.val_last] at hst hexp
    have hs : (⟨s, by omega⟩ : Fin (n + 1)) ≠ 0 := Fin.val_ne_zero_iff.1 (by simp only; omega)
    refine ⟨by omega, ht, fun j hj hjn => (isExpansionAt_iff h hJ hj hjn).2 ?_, _, hs,
      Fin.lt_def.2 hst, ?_⟩
    · have hj0 := Fin.val_ne_zero_iff.2 hj
      have hjn' : (j : ℕ) < n := hjn
      obtain hjs | hjs | hjs := lt_trichotomy (j : ℕ) s
      · exact .inl (hb j (by omega) hjs)
      · exact .inr ⟨.inl (hjs ▸ hs0), fun i hi hij => hb i (by omega) (by omega)⟩
      · exact (hexp j hjs (by omega)).imp_right fun h1 => ⟨.inr h1.2.1, h1.2.2⟩
    · have h1 := norm_eq h hJ hs (Fin.ne_of_lt hst)
      simp only at h1
      omega
  · rintro ⟨hn0, -, hexp, j₀, hj₀, hj₀n, hne⟩
    obtain rfl : t = Fin.last n := by
      by_contra h1
      obtain ⟨k, hk, e, -⟩ := hexp t h0 (Fin.lt_last_iff_ne_last.2 h1)
      exact not_isTight_of_eq_runVector h hk e ht
    obtain ⟨low, hJ⟩ := (JustRight.exists_justRightExcept_iff h (Fin.last n : Fin (n + 1))).2
      fun j hj hjn => by
        obtain ⟨k, hk, e, -⟩ := hexp j hj (Fin.lt_last_iff_ne_last.2 (Fin.val_ne_iff.1 hjn))
        exact (JustRight.isJustRight_iff h hj).2
          ⟨k, hk, (standardVector_eq_runVector_iff h hk).1 e⟩
    have hexp' (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) := (isExpansionAt_iff h hJ (j := ⟨j, by omega⟩)
      (Fin.val_ne_zero_iff.1 (by simp only; omega)) (Fin.lt_def.2 hjn)).1
        (hexp _ (Fin.val_ne_zero_iff.1 (by simp only; omega)) (Fin.lt_def.2 hjn))
    have hlow (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : low j < j :=
      (hJ j hj hjn.le (by rw [Fin.val_last]; omega)).1
    classical
    have hex : ∃ s, 1 ≤ s ∧ s < n ∧ low s + 1 ≠ s := by
      have h1 := norm_eq h hJ hj₀ hj₀n.ne
      exact ⟨j₀, Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hj₀), hj₀n, by omega⟩
    obtain ⟨s, ⟨hs1, hsn, hs⟩, hmin⟩ : ∃ s, (1 ≤ s ∧ s < n ∧ low s + 1 ≠ s) ∧
        Greene.JustRight.SmallBelow low s := ⟨Nat.find hex, Nat.find_spec hex, fun j hj hjs =>
      by_contra fun h => Nat.find_min hex hjs ⟨hj, hjs.trans (Nat.find_spec hex).2.1, h⟩⟩
    have h1 := hlow s hs1 hsn
    have hs0 : low s = 0 := ((hexp' s hs1 hsn).resolve_left hs).1.resolve_right fun hb => by
      have := hmin (low s + 1) (by omega) (by omega)
      simp only [Greene.JustRight.Big] at hb
      omega
    refine ⟨low, s, by omega, hsn, rfl, hmin, hs0, fun j hj hjn => ?_, hJ⟩
    rw [Fin.val_last] at hjn
    refine or_iff_not_imp_left.2 fun hne => ?_
    have h2 := hlow j (by omega) (by omega)
    have h3 := (hexp' j (by omega) (by omega)).resolve_left hne
    refine ⟨by simp only [Greene.JustRight.Big]; omega, h3.1.resolve_left fun h0 => ?_, h3.2⟩
    exact hs (h3.2 s (by omega) hj)

/-- **The forms with a tight vector.** For a changemaker `σ` with the tight index `t`, the supports
have one of the shapes of the proofs exactly when the standard basis has one of the official forms
with a tight vector. -/
theorem isTightShape_iff : IsTightShape (supports σ) t n ↔ IsTightForm σ := by
  rw [IsTightShape, IsTightForm, isEightShape_iff h h0 ht, isExpandedShape_iff h h0 ht,
    isBreakableShape₁_iff h h0 ht, isBreakableShape₂_iff h h0 ht, isBreakableShape₃_iff h h0 ht]

end Published3.Links.TightStructure
