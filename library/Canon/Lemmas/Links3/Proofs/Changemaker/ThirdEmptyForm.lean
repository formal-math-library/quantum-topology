import Canon.Lemmas.Links3.Proofs.Changemaker.OneGap

/-!
# The third form of a standard basis with a gappy vector

The proofs describe a standard basis with one gappy vector `v_g = -e_g + e_{g-1} + ⋯ + e_j + e_k` by
the numbers `g`, `k`, `j` and by the first indices `low i` of the other vectors.  In the third form
of the vectors up to `v_g` one has `j = k + 2` with `k ≥ 2`, and officially the norms
`|v_k| = k + 1` and `|v_{k+1}| = |v_{k+2}| = 3` are reported.

## Main result

* `Published3.Links.ThirdEmptyForm.isNothingShape₃_iff`
-/

open Finset Greene.Gappy

namespace Published3.Links.ThirdEmptyForm

open Changemaker

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g : Fin (n + 1)} {k j : ℕ}

/-- The norm that a list with a first entry reports. -/
theorem getD_lookup_cons (i a N : ℕ) (l : List (ℕ × ℕ)) :
    (((a, N) :: l).lookup i).getD 2 = if i = a then N else (l.lookup i).getD 2 := by
  by_cases h : i = a
  · simp [h]
  · rw [List.lookup_cons, beq_false_of_ne h, if_neg h]

/-- A list reports the vectors before the gappy one exactly when it has their norms. -/
theorem isReportedBy_Ici_iff (h : IsChangemaker σ) (hG : HasOneGap (supports σ) low g k j n)
    {l : List (ℕ × ℕ)} : IsReportedBy σ (Ici g) l ↔
      ∀ i : ℕ, 1 ≤ i → i < g → low i + (l.lookup i).getD 2 = i + 1 := by
  constructor
  · intro H i hi hig
    have h0 : (⟨i, by omega⟩ : Fin (n + 1)) ≠ 0 := Fin.val_ne_zero_iff.1 (by simp only; omega)
    have h1 := (H _ h0 fun he => (Fin.le_def.1 (mem_Ici.1 he)).not_gt hig).2
    rw [OneGap.norm_eq h hG h0 (Fin.val_ne_iff.1 hig.ne)] at h1
    simp only at h1
    omega
  · intro H i h0 hg
    have hig : i < g := not_le.1 fun he => hg (mem_Ici.2 he)
    refine ⟨OneGap.isJustRight h hG h0 hig.ne, ?_⟩
    have h1 := H i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h0)) hig
    rw [OneGap.norm_eq h hG h0 hig.ne]
    omega

/-- **The third form.**  The standard basis of a changemaker with one gappy vector
`v_g = -e_g + ⋯ + e_j + e_k` and no tight one has the third form of the proofs up to `v_g` exactly
when `j = k + 2` with `k ≥ 2` and the official report of the vectors before `v_g` is
`|v_k| = k + 1`, `|v_{k+1}| = |v_{k+2}| = 3`. -/
theorem isNothingShape₃_iff (h : IsChangemaker σ) (hG : HasOneGap (supports σ) low g k j n) :
    IsNothingShape₃ low g k j ↔ 2 ≤ k ∧ j = k + 2 ∧
      IsReportedBy σ (Ici g) [(k, k + 1), (k + 1, 3), (k + 2, 3)] := by
  have hjg : j < g := hG.2.2.2.1
  rw [isReportedBy_Ici_iff h hG]
  simp only [getD_lookup_cons, List.lookup_nil, Option.getD_none]
  constructor
  · rintro ⟨_, hk, rfl, rfl, h1, h2, h3, h4, h5⟩
    refine ⟨hk, rfl, fun i hi hig => ?_⟩
    have h6 := h1 i hi
    have h7 := h5 i
    split_ifs <;> subst_vars <;> omega
  · rintro ⟨hk, rfl, h1⟩
    have h2 := h1 k (by omega) (by omega)
    have h3 := h1 (k + 1) (by omega) (by omega)
    have h4 := h1 (k + 2) (by omega) (by omega)
    have h5 (i : ℕ) (hi : 1 ≤ i) (hig : i < g) (h6 : i < k ∨ k + 3 ≤ i) : low i + 1 = i := by
      have h7 := h1 i hi hig
      split_ifs at h7 <;> omega
    exact ⟨k, hk, rfl, rfl, fun i hi hik => h5 i hi (by omega) (.inl hik),
      by split_ifs at h2 <;> omega, by split_ifs at h3 <;> omega, by split_ifs at h4 <;> omega,
      fun i hi hig => h5 i (by omega) hig (.inr hi)⟩

end Published3.Links.ThirdEmptyForm
