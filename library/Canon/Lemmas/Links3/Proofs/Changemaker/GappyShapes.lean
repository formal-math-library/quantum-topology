import Canon.Lemmas.Links3.Proofs.Changemaker.ReportedNorms

/-!
# Families of standard bases with a gappy vector

The proofs describe the families of standard bases with a gappy vector `v_g` by the function `low`
with the just right vectors `-e_i + e_{i-1} + ⋯ + e_{low i}`. Here are the official descriptions of
six of them, by the form of `v_g` and by the norms of the vectors before `v_g`.

## Main results

* `Published3.Links.GappyShapes.isBaseShape₁_iff`
* `Published3.Links.GappyShapes.isBaseShape₂_iff`
* `Published3.Links.GappyShapes.isBaseShape₃_iff`
* `Published3.Links.GappyShapes.isNothingShape₁_iff`
* `Published3.Links.GappyShapes.isNothingShape₄_iff`
* `Published3.Links.GappyShapes.isNothingShape₅_iff`
-/

open Finset Greene Greene.Gappy

namespace Published3.Links.GappyShapes

open Changemaker ReportedNorms

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g : Fin (n + 1)} {k j : ℕ}
  (h : IsChangemaker σ) (hG : HasOneGap (supports σ) low g k j n)
include h hG

/-- Two norms that may differ from `2` before the gappy vector. -/
theorem isReportedBy_pair_iff (a b p q : ℕ) : IsReportedBy σ (Ici g) [(a, p), (b, q)] ↔
    ∀ i : ℕ, 1 ≤ i → i < g → i + 1 = low i + if i = a then p else if i = b then q else 2 := by
  simp only [isReportedBy_Ici_iff h hG, getD_lookup_cons, List.lookup_nil, Option.getD_none]

/-- **The second family** in which the vectors before `v_g` are not built from the empty basis by
expansions: `k = 1`, `j = 3`, and before `v_g` only `|v₂| = 3` and `|v₃| = 4` are not `2`. -/
theorem isBaseShape₂_iff : IsBaseShape₂ low g k j ↔
    IsGappyWith σ g 1 3 ∧ IsReportedBy σ (Ici g) [(2, 3), (3, 4)] := by
  rw [isGappyWith_iff h hG, isReportedBy_pair_iff h hG, IsBaseShape₂]
  have := hG.2.2.2.1
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h1.symm, h2.symm⟩, fun i hi hig => ?_⟩
    obtain rfl | rfl | rfl | h7 : i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega
    · simp [h3]
    · simp [h4]
    · simp [h5]
    · have := h6 i h7 hig
      rw [if_neg (by omega), if_neg (by omega)]
      omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 := h3 1 le_rfl (by omega)
    have h5 := h3 2 (by omega) (by omega)
    have h6 := h3 3 (by omega) (by omega)
    norm_num at h4 h5 h6
    refine ⟨h1.symm, h2.symm, h4, h5, h6, fun i hi hig => ?_⟩
    have h7 := h3 i (by omega) hig
    rw [if_neg (by omega), if_neg (by omega)] at h7
    omega

/-- The families with a vector `v_s` of norm `s + 1` and a vector `v_{s+2}` of norm `N`. -/
theorem isReportedBy_add_two_iff {s N : ℕ} (hs : 2 ≤ s) (hg : s + 2 < g) :
    IsReportedBy σ (Ici g) [(s, s + 1), (s + 2, N)] ↔ JustRight.SmallBelow low s ∧ low s = 0 ∧
      low (s + 1) = s ∧ low (s + 2) + N = s + 3 ∧ SmallBetween low (s + 3) g := by
  rw [isReportedBy_pair_iff h hG]
  constructor
  · intro H
    have h1 := H s (by omega) (by omega)
    have h2 := H (s + 1) (by omega) (by omega)
    have h3 := H (s + 2) (by omega) (by omega)
    have h4 (i : ℕ) (hi : 1 ≤ i) (hig : i < g) (his : i ≠ s) (his' : i ≠ s + 2) :
        low i + 1 = i := by
      have h5 := H i hi hig
      rw [if_neg his, if_neg his'] at h5
      omega
    norm_num at h1 h3
    exact ⟨fun i hi his => h4 i hi (by omega) (by omega) (by omega), h1,
      by have := h4 (s + 1) (by omega) (by omega) (by omega) (by omega); omega, by omega,
      fun i hi hig => h4 i (by omega) hig (by omega) (by omega)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ i hi hig
    obtain h6 | rfl | rfl | rfl | h6 : i < s ∨ i = s ∨ i = s + 1 ∨ i = s + 2 ∨ s + 3 ≤ i := by omega
    · have := h1 i hi h6
      rw [if_neg (by omega), if_neg (by omega)]
      omega
    · simp [h2]
    · rw [if_neg (by omega), if_neg (by omega), h3]
    · rw [if_neg (by omega), if_pos rfl, h4]
    · have := h5 i h6 hig
      rw [if_neg (by omega), if_neg (by omega)]
      omega

/-- **The third family** in which the vectors before `v_g` are not built from the empty basis by
expansions: `k = s - 1`, `j = s + 1`, and before `v_g` only `|v_s| = s + 1` and `|v_{s+2}| = 3` are
not `2`. -/
theorem isBaseShape₃_iff : IsBaseShape₃ low g k j ↔ ∃ s : ℕ, 2 ≤ s ∧ s + 2 < g ∧
    IsGappyWith σ g (s - 1) (s + 1) ∧ IsReportedBy σ (Ici g) [(s, s + 1), (s + 2, 3)] := by
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [isGappyWith_iff h hG]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h3, ⟨by omega, h2.symm⟩,
      (isReportedBy_add_two_iff h hG hs h3).2 ⟨h4, h5, h6, by omega, h8⟩⟩
  · rintro ⟨h3, ⟨h1, h2⟩, H⟩
    obtain ⟨h4, h5, h6, h7, h8⟩ := (isReportedBy_add_two_iff h hG hs h3).1 H
    exact ⟨by omega, h2.symm, h3, h4, h5, h6, by omega, h8⟩

/-- **The first family** in which the vectors before `v_g` are built from the empty basis by
expansions: `k = s - 1`, `j = s + 1`, and before `v_g` only `|v_s| = s + 1` and `|v_{s+2}| = 4` are
not `2`. -/
theorem isNothingShape₁_iff : IsNothingShape₁ low g k j ↔ ∃ s : ℕ, 2 ≤ s ∧ s + 2 < g ∧
    IsGappyWith σ g (s - 1) (s + 1) ∧ IsReportedBy σ (Ici g) [(s, s + 1), (s + 2, 4)] := by
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [isGappyWith_iff h hG]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h3, ⟨by omega, h2.symm⟩,
      (isReportedBy_add_two_iff h hG hs h3).2 ⟨h4, h5, h6, by omega, h8⟩⟩
  · rintro ⟨h3, ⟨h1, h2⟩, H⟩
    obtain ⟨h4, h5, h6, h7, h8⟩ := (isReportedBy_add_two_iff h hG hs h3).1 H
    exact ⟨by omega, h2.symm, h3, h4, h5, h6, by omega, h8⟩

/-- **The fourth family** in which the vectors before `v_g` are built from the empty basis by
expansions: `k = 1`, and before `v_g` only `|v₂| = 3`, `|v_j| = j` and `|v_{j+1}| = 3` are not
`2`. -/
theorem isNothingShape₄_iff : IsNothingShape₄ low g k j ↔ j + 1 < g ∧ IsGappyWith σ g 1 j ∧
    IsReportedBy σ (Ici g) [(2, 3), (j, j), (j + 1, 3)] := by
  have h1 := hG.2.2.1
  rw [isReportedBy_Ici_iff h hG, isGappyWith_iff h hG]
  simp only [getD_lookup_cons, List.lookup_nil, Option.getD_none, and_true]
  constructor
  · rintro ⟨rfl, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h2, rfl, fun i hi hig => ?_⟩
    have h9 := h5 i
    have h10 := h8 i
    obtain rfl | h11 := hi.eq_or_lt <;> split_ifs <;> subst_vars <;> omega
  · rintro ⟨h2, rfl, H⟩
    refine ⟨rfl, h2, ?_, ?_, fun i _ _ => ?_, ?_, ?_, fun i _ _ => ?_⟩
    on_goal 1 => have h3 := H 1
    on_goal 2 => have h3 := H 2
    on_goal 3 => have h3 := H i
    on_goal 4 => have h3 := H j
    on_goal 5 => have h3 := H (j + 1)
    on_goal 6 => have h3 := H i
    all_goals split_ifs at h3 <;> omega

/-- **The fifth family** in which the vectors before `v_g` are built from the empty basis by
expansions: `k = 1`, and before `v_g` only `|v₂| = 3` and `|v_j| = j` are not `2`. -/
theorem isNothingShape₅_iff : IsNothingShape₅ low g k j ↔
    IsGappyWith σ g 1 j ∧ IsReportedBy σ (Ici g) [(2, 3), (j, j)] := by
  have h1 := hG.2.2.1
  have h2 := hG.2.2.2.1
  rw [isReportedBy_pair_iff h hG, isGappyWith_iff h hG]
  constructor
  · rintro ⟨rfl, h3, h4, h5, h6, h7⟩
    refine ⟨⟨rfl, rfl⟩, fun i hi hig => ?_⟩
    have h8 := h5 i
    have h9 := h7 i
    obtain rfl | h11 := hi.eq_or_lt <;> split_ifs <;> subst_vars <;> omega
  · rintro ⟨⟨rfl, -⟩, H⟩
    refine ⟨rfl, ?_, ?_, fun i _ _ => ?_, ?_, fun i _ _ => ?_⟩
    on_goal 1 => have h3 := H 1
    on_goal 2 => have h3 := H 2
    on_goal 3 => have h3 := H i
    on_goal 4 => have h3 := H j
    on_goal 5 => have h3 := H i
    all_goals split_ifs at h3 <;> omega

/-- **The first family** in which the vectors before `v_g` are not built from the empty basis by
expansions: `k = s`, `j = s + 2`, and before `v_g` only `|v_s| = s + 1`, `|v_{s+1}| = 3` and
`|v_{s+2}| = 4` are not `2`. -/
theorem isBaseShape₁_iff : IsBaseShape₁ low g k j ↔ ∃ s : ℕ, 2 ≤ s ∧ IsGappyWith σ g s (s + 2) ∧
    IsReportedBy σ (Ici g) [(s, s + 1), (s + 1, 3), (s + 2, 4)] := by
  have h1 := hG.2.2.2.1
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [isReportedBy_Ici_iff h hG, isGappyWith_iff h hG]
  simp only [getD_lookup_cons, List.lookup_nil, Option.getD_none]
  constructor
  · rintro ⟨rfl, rfl, h3, h4, h5, h6, h7⟩
    refine ⟨⟨rfl, rfl⟩, fun i hi hig => ?_⟩
    have h8 := h3 i
    have h9 := h7 i
    split_ifs <;> subst_vars <;> omega
  · rintro ⟨⟨rfl, rfl⟩, H⟩
    refine ⟨rfl, rfl, fun i _ _ => ?_, ?_, ?_, ?_, fun i _ _ => ?_⟩
    on_goal 1 => have h3 := H i
    on_goal 2 => have h3 := H s
    on_goal 3 => have h3 := H (s + 1)
    on_goal 4 => have h3 := H (s + 2)
    on_goal 5 => have h3 := H i
    all_goals split_ifs at h3 <;> omega

end Published3.Links.GappyShapes
