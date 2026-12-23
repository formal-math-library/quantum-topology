import Canon.Lemmas.Greene.Gappy.Shapes
import Canon.Lemmas.Links3.Changemaker.LargestChange
import Canon.Lemmas.Links3.Proofs.Changemaker.JustRight
import Canon.Published3.Changemaker.ReportedNorms

/-!
# Standard bases with one gappy vector

The proofs record a standard basis without tight vectors and with one gappy vector `v_g` by three
numbers `g`, `k`, `j`, and by the function `low` with `vᵢ = -eᵢ + eᵢ₋₁ + ⋯ + e_{low i}` for the
other indices. Officially the other vectors are reported by their norms. The norm of `vᵢ` is
`i + 1 - low i`, so each family of standard bases in the one form is one in the other form.

## Main results

* `Published3.Links.ReportedNorms.isGappyWith`: the gappy vector.
* `Published3.Links.ReportedNorms.isReportedBy_iff`: reported vectors in terms of `low`; for all
  vectors but `v_g` and for those before `v_g` in `isReportedBy_singleton_iff` and
  `isReportedBy_Ici_iff`.
-/

open Finset

namespace Published3.Links.ReportedNorms

open Changemaker Greene.Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g : Fin (n + 1)} {k j : ℕ}
  {E : Finset (Fin (n + 1))} {l : List (ℕ × ℕ)}

/-- The norm that a list reports. -/
theorem getD_lookup_cons (a N i : ℕ) : (((a, N) :: l).lookup i).getD 2 =
    if i = a then N else (l.lookup i).getD 2 := by
  rw [List.lookup_cons]
  split_ifs with h
  · rw [h, beq_self_eq_true, Option.getD_some]
  · rw [beq_false_of_ne h]

/-- **The gappy vector** of a standard basis with one gap. -/
theorem isGappyWith (h : IsChangemaker σ) (hG : HasOneGap (supports σ) low g k j n) :
    IsGappyWith σ g k j := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := hG
  have hm (i : Fin (n + 1)) : i ∈ changeSet σ g ↔ (i : ℕ) = k ∨ j ≤ i ∧ i < g := by
    rw [← StandardBasis.maxSet_eq, ← mem_supports, h3, mem_insert, mem_Ico, Fin.lt_def]
  have ht : ¬ IsTight σ g := JustRight.not_isTight_of_nonempty h
    ⟨⟨k, by omega⟩, (hm _).2 (Or.inl rfl)⟩
  refine ⟨h1, h2, fun i => ?_⟩
  rw [standardVector_apply h ht]
  simp only [hm]

/-- The gappy vector determines the two numbers. -/
theorem isGappyWith_iff (h : IsChangemaker σ) (hG : HasOneGap (supports σ) low g k j n)
    {k' j' : ℕ} : IsGappyWith σ g k' j' ↔ k' = k ∧ j' = j := by
  obtain ⟨h1, h2, h3⟩ := isGappyWith h hG
  refine ⟨fun ⟨h4, h5, h6⟩ => ?_, ?_⟩
  · have key (i : ℕ) (hi : i < g) : (i = k' ∨ j' ≤ i) ↔ (i = k ∨ j ≤ i) := by
      have h7 : (⟨i, hi.trans g.2⟩ : Fin (n + 1)) < g := hi
      have h8 := (h6 ⟨i, hi.trans g.2⟩).symm.trans (h3 _)
      rw [if_neg h7.ne, if_neg h7.ne] at h8
      simp only [h7, and_true] at h8
      split_ifs at h8 <;> omega
    have h7 := key k' (by omega)
    have h8 := key k (by omega)
    have h9 := key j' h5
    have h10 := key j h2
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨h1, h2, h3⟩

/-- **Reported vectors.** The norm of `vᵢ` is `i + 1 - low i`. -/
theorem isReportedBy_iff (h : IsChangemaker σ) (hG : HasOneGap (supports σ) low g k j n)
    (hE : g ∈ E) : IsReportedBy σ E l ↔
      ∀ i, i ≠ 0 → i ∉ E → (i : ℕ) + 1 = low i + (l.lookup (i : ℕ)).getD 2 := by
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hiE => ?_
  obtain ⟨h1, h2⟩ := hG.2.2.2.2.2 i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hi))
    (by omega) fun hig => hiE (Fin.ext hig ▸ hE)
  have hJ : IsJustRight σ i := (JustRight.isJustRight_iff h hi).2 ⟨low i, h1, h2⟩
  have h3 : #(changeSet σ i) = i - low i := by
    rw [← Nat.card_Ico, ← h2, supports, dif_pos i.2, card_map, StandardBasis.maxSet_eq]
  rw [and_iff_right hJ, norm_standardVector h hJ.1, h3, Nat.cast_inj]
  omega

/-- All vectors but the gappy one. -/
theorem isReportedBy_singleton_iff (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) : IsReportedBy σ {g} l ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ n → i ≠ g → i + 1 = low i + (l.lookup i).getD 2 := by
  rw [isReportedBy_iff h hG (mem_singleton_self g)]
  constructor
  · intro H i h1 h2 h3
    exact H ⟨i, by omega⟩ (Fin.val_ne_zero_iff.1 (Nat.one_le_iff_ne_zero.1 h1))
      fun h4 => h3 (congrArg Fin.val (mem_singleton.1 h4))
  · intro H i h1 h2
    exact H i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h1)) (by omega)
      fun h3 => h2 (mem_singleton.2 (Fin.ext h3))

/-- The vectors before the gappy one. -/
theorem isReportedBy_Ici_iff (h : IsChangemaker σ) (hG : HasOneGap (supports σ) low g k j n) :
    IsReportedBy σ (Ici g) l ↔ ∀ i : ℕ, 1 ≤ i → i < g → i + 1 = low i + (l.lookup i).getD 2 := by
  rw [isReportedBy_iff h hG (mem_Ici.2 le_rfl)]
  constructor
  · intro H i h1 h2
    exact H ⟨i, by omega⟩ (Fin.val_ne_zero_iff.1 (Nat.one_le_iff_ne_zero.1 h1))
      fun h3 => (Fin.le_def.1 (mem_Ici.1 h3)).not_gt h2
  · intro H i h1 h2
    exact H i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h1))
      (Fin.lt_def.1 (not_le.1 fun h3 => h2 (mem_Ici.2 h3)))

end Published3.Links.ReportedNorms
