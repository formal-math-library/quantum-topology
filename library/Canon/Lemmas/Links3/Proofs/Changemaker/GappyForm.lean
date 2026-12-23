import Canon.Lemmas.Links3.Proofs.Changemaker.GappyExpansion
import Canon.Lemmas.Links3.Proofs.Changemaker.GappyShapes
import Canon.Lemmas.Links3.Proofs.Changemaker.ReportedNorms
import Canon.Lemmas.Links3.Proofs.Changemaker.ThirdEmptyForm
import Canon.Published3.Changemaker.GappyForm

/-!
# The list of standard bases with a gappy vector

The proofs describe a standard basis with one gappy vector `v_g = -e_g + e_{g-1} + ⋯ + e_j + e_k`
and no tight one by the numbers `g`, `k`, `j` and by the first indices `low i` of the other vectors.
Officially the norms that differ from `2` are reported.  Here the two lists of such bases are
compared.  The list of the proofs consists of the official one and of two families which are missing
in the source, both with `|v_{g+1}| = 4`:

* `g = s + 2`, `v_g = -e_{s+2} + e_{s+1} + e_{s-1}` and `|v_s| = s + 1`, for `s ≥ 2`,
* `g = i + 1`, `v_g = -e_{i+1} + e_i + e_1`, `|v_2| = 3` and `|v_i| = i`.

The changemaker `(1, 1, 2, 2, 3, 7)` belongs to the first one.

## Main results

* `Published3.Links.GappyForm.hasShortTail_iff`: the vectors after the gappy one.
* `Published3.Links.GappyForm.isTriangleShape_iff`: the family with a triangle.
* `Published3.Links.GappyForm.isGappyShape_iff`: the whole list.
* `Published3.Links.GappyForm.isGappyShape_and_not_isGappyForm`: an example which only belongs to
  the list of the proofs.
-/

open Finset Greene Greene.Gappy

namespace Published3.Links.GappyForm

open Changemaker ReportedNorms

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g : Fin (n + 1)} {k j : ℕ}

/-- The vectors before and after the gappy one are reported separately. -/
theorem isReportedBy_append_iff {l : List (ℕ × ℕ)} (hl : ∀ p ∈ l, p.1 ≤ g) (N : ℕ) :
    IsReportedBy σ {g} (l ++ [((g : ℕ) + 1, N)]) ↔
      IsReportedBy σ (Ici g) l ∧ IsReportedBy σ (Iic g) [((g : ℕ) + 1, N)] := by
  have h1 (i : ℕ) (hi : i < g) : (l ++ [((g : ℕ) + 1, N)]).lookup i = l.lookup i := by
    rw [List.lookup_append, List.lookup_cons, beq_false_of_ne (by omega), List.lookup_nil,
      Option.or_none]
  have h2 (i : ℕ) (hi : g < i) :
      (l ++ [((g : ℕ) + 1, N)]).lookup i = [((g : ℕ) + 1, N)].lookup i := by
    rw [List.lookup_append, List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
      ((hl p hp).trans_lt hi).ne', Option.none_or]
  constructor
  · refine fun H => ⟨fun i hi hig => ?_, fun i hi hig => ?_⟩
    · have hlt : i < g := not_le.1 fun h => hig (mem_Ici.2 h)
      exact h1 i hlt ▸ H i hi (notMem_singleton.2 hlt.ne)
    · have hlt : g < i := not_le.1 fun h => hig (mem_Iic.2 h)
      exact h2 i hlt ▸ H i hi (notMem_singleton.2 hlt.ne')
  · intro H i hi hig
    rcases lt_or_gt_of_ne (notMem_singleton.1 hig) with hlt | hlt
    · exact (h1 i hlt).symm ▸ H.1 i hi fun h => (mem_Ici.1 h).not_gt hlt
    · exact (h2 i hlt).symm ▸ H.2 i hi fun h => (mem_Iic.1 h).not_gt hlt

variable (h : IsChangemaker σ) (hG : HasOneGap (supports σ) low g k j n)
include h hG

/-- One norm that may differ from `2` after the gappy vector. -/
theorem isReportedBy_Iic_iff (N : ℕ) : IsReportedBy σ (Iic g) [((g : ℕ) + 1, N)] ↔
    (g : ℕ) = n ∨
      ((g : ℕ) < n ∧ low (g + 1) + N = g + 2 ∧ SmallBetween low (g + 2) (n + 1)) := by
  rw [isReportedBy_iff h hG (mem_Iic.2 le_rfl)]
  simp only [getD_lookup_cons, List.lookup_nil, Option.getD_none]
  constructor
  · intro H
    have key (i : ℕ) (hi : g < i) (hin : i ≤ n) :
        i + 1 = low i + if i = g + 1 then N else 2 :=
      H ⟨i, by omega⟩ (Fin.val_ne_zero_iff.1 (by simp only; omega))
        fun h => (Fin.le_def.1 (mem_Iic.1 h)).not_gt hi
    refine g.is_le.eq_or_lt.imp_right fun hn => ⟨hn, ?_, fun i hi hin => ?_⟩
    · have := key (g + 1) (by omega) (by omega)
      rw [if_pos rfl] at this
      omega
    · have := key i (by omega) (by omega)
      rw [if_neg (by omega)] at this
      omega
  · rintro H i - hig
    have hlt : (g : ℕ) < i := not_le.1 fun h => hig (mem_Iic.2 h)
    obtain H | ⟨-, h1, h2⟩ := H
    · omega
    · split_ifs with hi
      · rw [hi]
        omega
      · have := h2 i (by omega) i.2
        omega

/-- **The vectors after the gappy one.** -/
theorem hasShortTail_iff :
    HasShortTail low g n ↔ IsReportedBy σ (Iic g) [((g : ℕ) + 1, 3)] := by
  rw [isReportedBy_Iic_iff h hG, HasShortTail]
  refine or_congr Iff.rfl (and_congr_right fun _ => and_congr_left fun _ => ?_)
  omega

/-- The norms before the gappy vector when only the first long vector has another norm than `2`. -/
theorem isReportedBy_first_iff {s : ℕ} (hs : 2 ≤ s) (hg : (g : ℕ) = s + 2) :
    IsReportedBy σ (Ici g) [(s, s + 1)] ↔
      JustRight.SmallBelow low s ∧ low s = 0 ∧ low (s + 1) = s := by
  rw [isReportedBy_Ici_iff h hG]
  simp only [getD_lookup_cons, List.lookup_nil, Option.getD_none]
  constructor
  · intro H
    have h1 := H s (by omega) (by omega)
    have h2 := H (s + 1) (by omega) (by omega)
    rw [if_pos rfl] at h1
    rw [if_neg (by omega)] at h2
    refine ⟨fun i hi his => ?_, by omega, by omega⟩
    have := H i hi (by omega)
    rw [if_neg his.ne] at this
    omega
  · rintro ⟨h1, h2, h3⟩ i hi hig
    obtain his | rfl | rfl : i < s ∨ i = s ∨ i = s + 1 := by omega
    · have := h1 i hi his
      rw [if_neg his.ne]
      omega
    · rw [if_pos rfl, h2, zero_add]
    · rw [if_neg (by omega), h3]

/-- The families in which `g = s + 2` is not the last index. -/
theorem isReportedBy_add_two_iff {s N : ℕ} (hs : 2 ≤ s) (hg : (g : ℕ) = s + 2)
    (hn : (g : ℕ) < n) : IsReportedBy σ {g} [(s, s + 1), ((g : ℕ) + 1, N)] ↔
      (JustRight.SmallBelow low s ∧ low s = 0 ∧ low (s + 1) = s) ∧
        low (g + 1) + N = g + 2 ∧ SmallBetween low (g + 2) (n + 1) := by
  rw [← isReportedBy_first_iff h hG hs hg]
  refine (isReportedBy_append_iff (l := [(s, s + 1)]) (by simp; omega) N).trans
    (and_congr_right' ?_)
  rw [isReportedBy_Iic_iff h hG, or_iff_right hn.ne, and_iff_right hn]

/-- **The family with a triangle.** -/
theorem isTriangleShape_iff : IsTriangleShape low g k j n ↔ (g : ℕ) < n ∧ ∃ s : ℕ, 2 ≤ s ∧
    (g : ℕ) = s + 2 ∧ IsGappyWith σ g (s - 1) (s + 1) ∧
      IsReportedBy σ {g} [(s, s + 1), (s + 3, 5)] := by
  rw [IsTriangleShape, ← exists_and_left]
  refine exists_congr fun s => ?_
  rw [isGappyWith_iff h hG]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨h5, h1, h4, ⟨by omega, h3.symm⟩, ?_⟩
    rw [show s + 3 = g + 1 by omega, isReportedBy_add_two_iff h hG h1 h4 h5]
    exact ⟨⟨h6, h7, h8⟩, by omega, h10⟩
  · rintro ⟨h5, h1, h4, ⟨h2, h3⟩, H⟩
    rw [show s + 3 = g + 1 by omega, isReportedBy_add_two_iff h hG h1 h4 h5] at H
    obtain ⟨⟨h6, h7, h8⟩, h9, h10⟩ := H
    exact ⟨h1, by omega, h3.symm, h4, h5, h6, h7, h8, by omega, h10⟩

/-- The second family that is missing in print. -/
theorem isExtraShape₂_iff : IsExtraShape₂ low g k j n ↔ (g : ℕ) < n ∧ ∃ s : ℕ, 2 ≤ s ∧
    (g : ℕ) = s + 2 ∧ IsGappyWith σ g (s - 1) (s + 1) ∧
      IsReportedBy σ {g} [(s, s + 1), ((g : ℕ) + 1, 4)] := by
  rw [IsExtraShape₂, ← exists_and_left]
  refine exists_congr fun s => ?_
  rw [isGappyWith_iff h hG]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h5, h1, h4, ⟨by omega, h3.symm⟩,
      (isReportedBy_add_two_iff h hG h1 h4 h5).2 ⟨⟨h6, h7, h8⟩, by omega, h10⟩⟩
  · rintro ⟨h5, h1, h4, ⟨h2, h3⟩, H⟩
    obtain ⟨⟨h6, h7, h8⟩, h9, h10⟩ := (isReportedBy_add_two_iff h hG h1 h4 h5).1 H
    exact ⟨h1, by omega, h3.symm, h4, h5, h6, h7, h8, by omega, h10⟩

/-- The first family that is missing in print. -/
theorem isExtraShape₁_iff : IsExtraShape₁ low g k j n ↔ (g : ℕ) < n ∧ (g : ℕ) = j + 1 ∧
    IsGappyWith σ g 1 j ∧ IsReportedBy σ {g} [(2, 3), (j, j), ((g : ℕ) + 1, 4)] := by
  have h1 := hG.2.2.1
  have h2 := isReportedBy_Iic_iff h hG 4
  have h3 (hg : (g : ℕ) = j + 1) :=
    isReportedBy_append_iff (σ := σ) (g := g) (l := [(2, 3), (j, j)]) (by simp; omega) 4
  constructor
  · rintro ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    obtain ⟨h13, h14⟩ := (GappyShapes.isNothingShape₅_iff h hG).1
      ⟨h4, h7, h8, h9, h10, fun i _ _ => by omega⟩
    exact ⟨h6, h5, h13, (h3 h5).2 ⟨h14, h2.2 (.inr ⟨h6, by omega, h12⟩)⟩⟩
  · rintro ⟨h6, h5, h13, H⟩
    obtain ⟨h14, h15⟩ := (h3 h5).1 H
    obtain ⟨h4, h7, h8, h9, h10, -⟩ := (GappyShapes.isNothingShape₅_iff h hG).2 ⟨h13, h14⟩
    obtain ⟨-, h11, h12⟩ := (h2.1 h15).resolve_left h6.ne
    exact ⟨h4, h5, h6, h7, h8, h9, h10, by omega, h12⟩

/-- If `g = s + 2` is the last index, the vectors before `v_g` are expansions. -/
theorem isNothingShape₂_of_add_two {s N : ℕ} (hs : 2 ≤ s) (hg : (g : ℕ) = s + 2)
    (hw : IsGappyWith σ g (s - 1) (s + 1))
    (hl : IsReportedBy σ {g} [(s, s + 1), ((g : ℕ) + 1, N)]) : IsNothingShape₂ low g k j := by
  obtain ⟨h1, h2⟩ := (isGappyWith_iff h hG).1 hw
  obtain ⟨h3, h4, h5⟩ := (isReportedBy_first_iff h hG hs hg).1
    ((isReportedBy_append_iff (l := [(s, s + 1)]) (by simp; omega) N).1 hl).1
  obtain rfl : k + 1 = s := by omega
  refine ⟨k + 1, hs, le_rfl, h2.symm, h3, h4, fun i _ _ => by omega, ?_, fun i hi hig => ?_⟩
  · rw [JustRight.Big]
    omega
  · obtain rfl : i = k + 1 + 1 := by omega
    rw [h5]

/-- **The whole list.**  The standard basis of a changemaker with one gappy vector and no tight one
is in the list of the proofs exactly when it has one of the official forms or belongs to one of the
two families that are missing in print. -/
theorem isGappyShape_iff : IsGappyShape low g k j n ↔ IsGappyForm σ g ∨
    (∃ s : ℕ, 2 ≤ s ∧ (g : ℕ) = s + 2 ∧ IsGappyWith σ g (s - 1) (s + 1) ∧
      IsReportedBy σ {g} [(s, s + 1), ((g : ℕ) + 1, 4)]) ∨
    ∃ i : ℕ, (g : ℕ) = i + 1 ∧ IsGappyWith σ g 1 i ∧
      IsReportedBy σ {g} [(2, 3), (i, i), ((g : ℕ) + 1, 4)] := by
  have hw' {k' j' : ℕ} (hw : IsGappyWith σ g k' j') := (isGappyWith_iff h hG).1 hw
  have hkj := hG.2.2.1
  have hjg := hG.2.2.2.1
  have key {l : List (ℕ × ℕ)} (hl : ∀ p ∈ l, p.1 ≤ g) :
      IsReportedBy σ {g} (l ++ [((g : ℕ) + 1, 3)]) ↔
        IsReportedBy σ (Ici g) l ∧ HasShortTail low g n := by
    rw [isReportedBy_append_iff hl, hasShortTail_iff h hG]
  constructor
  · rintro (⟨hn, H⟩ | ⟨H, ht⟩ | H | H | H)
    · exact .inl (OneGap.isGappyForm_of_isNothingShape₂ h hG hn H)
    · left
      rcases H with H | H | H | H | H | H | H
      · obtain ⟨s, hs, hg, hw, hl⟩ := (GappyShapes.isNothingShape₁_iff h hG).1 H
        exact .empty₁ s hs hg hw ((key (by simp; omega)).2 ⟨hl, ht⟩)
      · obtain ⟨hk, rfl, hl⟩ := (ThirdEmptyForm.isNothingShape₃_iff h hG).1 H
        exact .empty₃ k hk (isGappyWith h hG) ((key (by simp; omega)).2 ⟨hl, ht⟩)
      · obtain ⟨hg, hw, hl⟩ := (GappyShapes.isNothingShape₄_iff h hG).1 H
        exact .empty₄ j hg hw ((key (by simp; omega)).2 ⟨hl, ht⟩)
      · obtain ⟨hw, hl⟩ := (GappyShapes.isNothingShape₅_iff h hG).1 H
        have := hw' hw
        exact .empty₅ j hw ((key (by simp; omega)).2 ⟨hl, ht⟩)
      · obtain ⟨s, hs, hw, hl⟩ := (GappyShapes.isBaseShape₁_iff h hG).1 H
        have := hw' hw
        exact .base₁ s hs hw ((key (by simp; omega)).2 ⟨hl, ht⟩)
      · obtain ⟨hw, hl⟩ := (GappyShapes.isBaseShape₂_iff h hG).1 H
        have := hw' hw
        exact .base₂ hw ((key (by simp; omega)).2 ⟨hl, ht⟩)
      · obtain ⟨s, hs, hg, hw, hl⟩ := (GappyShapes.isBaseShape₃_iff h hG).1 H
        exact .base₃ s hs hg hw ((key (by simp; omega)).2 ⟨hl, ht⟩)
    · obtain ⟨-, s, hs, hg, hw, hl⟩ := (isTriangleShape_iff h hG).1 H
      exact .inl (.triangle s hs hg hw hl)
    · obtain ⟨-, H⟩ := (isExtraShape₁_iff h hG).1 H
      exact .inr (.inr ⟨_, H⟩)
    · exact .inr (.inl ((isExtraShape₂_iff h hG).1 H).2)
  · rintro (H | ⟨s, hs, hg, hw, hl⟩ | ⟨i, hg, hw, hl⟩)
    · obtain ⟨k', hn, hw, he, hl⟩ | ⟨s, hs, hg, hw, hl⟩ | ⟨s, hs, hw, hl⟩ | ⟨i, hg, hw, hl⟩ |
        ⟨i, hw, hl⟩ | ⟨s, hs, hw, hl⟩ | ⟨hw, hl⟩ | ⟨s, hs, hg, hw, hl⟩ | ⟨s, hs, hg, hw, hl⟩ := H
      all_goals obtain ⟨h1, h2⟩ := hw' hw
      · subst h1 h2
        exact .inl ⟨hn, (OneGap.isNothingShape₂_iff h hG).2 ⟨rfl, he, hl⟩⟩
      · obtain ⟨hl, ht⟩ := (key (l := [(s, s + 1), (s + 2, 4)]) (by simp; omega)).1 hl
        exact .inr (.inl ⟨.inl ((GappyShapes.isNothingShape₁_iff h hG).2 ⟨s, hs, hg, hw, hl⟩), ht⟩)
      · obtain ⟨hl, ht⟩ := (key (l := [(s, s + 1), (s + 1, 3), (s + 2, 3)]) (by simp; omega)).1 hl
        subst h1 h2
        exact .inr (.inl ⟨.inr (.inl ((ThirdEmptyForm.isNothingShape₃_iff h hG).2 ⟨hs, rfl, hl⟩)),
          ht⟩)
      · obtain ⟨hl, ht⟩ := (key (l := [(2, 3), (i, i), (i + 1, 3)]) (by simp; omega)).1 hl
        subst h2
        exact .inr (.inl ⟨.inr (.inr (.inl ((GappyShapes.isNothingShape₄_iff h hG).2
          ⟨hg, hw, hl⟩))), ht⟩)
      · obtain ⟨hl, ht⟩ := (key (l := [(2, 3), (i, i)]) (by simp; omega)).1 hl
        subst h2
        exact .inr (.inl ⟨.inr (.inr (.inr (.inl ((GappyShapes.isNothingShape₅_iff h hG).2
          ⟨hw, hl⟩)))), ht⟩)
      · obtain ⟨hl, ht⟩ := (key (l := [(s, s + 1), (s + 1, 3), (s + 2, 4)]) (by simp; omega)).1 hl
        exact .inr (.inl ⟨.inr (.inr (.inr (.inr (.inl ((GappyShapes.isBaseShape₁_iff h hG).2
          ⟨s, hs, hw, hl⟩))))), ht⟩)
      · obtain ⟨hl, ht⟩ := (key (l := [(2, 3), (3, 4)]) (by simp; omega)).1 hl
        exact .inr (.inl ⟨.inr (.inr (.inr (.inr (.inr (.inl
          ((GappyShapes.isBaseShape₂_iff h hG).2 ⟨hw, hl⟩)))))), ht⟩)
      · obtain ⟨hl, ht⟩ := (key (l := [(s, s + 1), (s + 2, 3)]) (by simp; omega)).1 hl
        exact .inr (.inl ⟨.inr (.inr (.inr (.inr (.inr (.inr
          ((GappyShapes.isBaseShape₃_iff h hG).2 ⟨s, hs, hg, hw, hl⟩)))))), ht⟩)
      · obtain hn | hn := g.is_le.eq_or_lt
        · refine .inl ⟨hn, isNothingShape₂_of_add_two h hG hs hg hw (N := 5) ?_⟩
          rwa [show (g : ℕ) + 1 = s + 3 by omega]
        · exact .inr (.inr (.inl ((isTriangleShape_iff h hG).2 ⟨hn, s, hs, hg, hw, hl⟩)))
    · obtain hn | hn := g.is_le.eq_or_lt
      · exact .inl ⟨hn, isNothingShape₂_of_add_two h hG hs hg hw hl⟩
      · exact .inr (.inr (.inr (.inr ((isExtraShape₂_iff h hG).2 ⟨hn, s, hs, hg, hw, hl⟩))))
    · obtain ⟨h1, rfl⟩ := hw' hw
      obtain hn | hn := g.is_le.eq_or_lt
      · have hl := ((isReportedBy_append_iff (l := [(2, 3), (i, i)]) (by simp; omega) 4).1 hl).1
        exact .inr (.inl ⟨.inr (.inr (.inr (.inl ((GappyShapes.isNothingShape₅_iff h hG).2
          ⟨hw, hl⟩)))), .inl hn⟩)
      · exact .inr (.inr (.inr (.inl ((isExtraShape₁_iff h hG).2 ⟨hn, hg, hw, hl⟩))))

omit h hG

/-- The standard basis of the numbers `(1, 1, 2, 2, 3, 7)` has the gappy vector
`v₄ = -e₄ + e₃ + e₁`. -/
theorem hasOneGap_missing :
    HasOneGap (supports ![1, 1, 2, 2, 3, 7]) (![0, 0, 0, 2, 0, 2] ∘ Fin.ofNat 6) 4 1 3 5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide +kernel, fun i hi hin hig => ?_⟩
  interval_cases i <;> first | exact absurd rfl hig | decide +kernel

/-- The numbers `(1, 1, 2, 2, 3, 7)` are a changemaker. -/
theorem isChangemaker_missing : IsChangemaker ![1, 1, 2, 2, 3, 7] where
  zero_eq := rfl
  monotone := by decide
  exists_sum_eq m h0 h1 := by
    have h2 : ∀ m : Fin 17, ∃ A : Finset (Fin 6), ∑ i ∈ A, ![1, 1, 2, 2, 3, 7] i = (m : ℤ) := by
      decide +kernel
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact h2 ⟨m, Int.lt_add_one_iff.2 h1 |> Int.ofNat_lt.1⟩

/-- **An example which only belongs to the list of the proofs.** -/
theorem isGappyShape_and_not_isGappyForm :
    IsGappyShape (![0, 0, 0, 2, 0, 2] ∘ Fin.ofNat 6) 4 1 3 5 ∧
      ¬ IsGappyForm ![1, 1, 2, 2, 3, 7] 4 := by
  refine ⟨.inr (.inr (.inr (.inr ⟨2, le_rfl, rfl, rfl, rfl, by decide, fun i h1 h2 => ?_, rfl, rfl,
    rfl, fun i h1 h2 => by omega⟩))), fun H => ?_⟩
  · interval_cases i
    rfl
  · have hG : HasOneGap _ _ (4 : Fin 6) 1 3 5 := hasOneGap_missing
    have hw' {k j : ℕ} (hw : IsGappyWith ![1, 1, 2, 2, 3, 7] 4 k j) : k = 1 ∧ j = 3 :=
      (isGappyWith_iff isChangemaker_missing hG).1 hw
    have hl' {l : List (ℕ × ℕ)} (hl : IsReportedBy ![1, 1, 2, 2, 3, 7] {4} l) :
        6 = 2 + (l.lookup 5).getD 2 :=
      (isReportedBy_singleton_iff isChangemaker_missing hG).1 hl 5 (by decide) le_rfl (by decide)
    cases H with
    | expansions k hn => exact absurd hn (by decide)
    | empty₁ s hs hg =>
      have h1 : s + 2 < 4 := hg
      omega
    | empty₃ s hs hw => exact absurd (hw' hw).1 (by omega)
    | empty₄ i hg hw =>
      obtain ⟨-, rfl⟩ := hw' hw
      exact absurd hg (by decide)
    | empty₅ i hw hl =>
      obtain ⟨-, rfl⟩ := hw' hw
      exact absurd (hl' hl) (by decide)
    | base₁ s hs hw => exact absurd (hw' hw).1 (by omega)
    | base₂ hw hl => exact absurd (hl' hl) (by decide)
    | base₃ s hs hg =>
      have h1 : s + 2 < 4 := hg
      omega
    | triangle s hs hg hw hl =>
      obtain rfl : 2 = s := Nat.add_right_cancel (m := 2) hg
      exact absurd (hl' hl) (by decide)

end Published3.Links.GappyForm
