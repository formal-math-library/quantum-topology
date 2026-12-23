import Canon.Lemmas.Greene.Gappy.Bridge
import Canon.Lemmas.Greene.Tight.Shapes
import Canon.Lemmas.Links3.Proofs.Changemaker.StandardBasis

/-!
# Just right vectors of a standard basis

The proofs record the vectors `-e_j + e_{j-1} + ⋯ + e_{low j}` of the standard basis of a
changemaker lattice by the function `low`.  They are the official just right vectors.

## Main results

* `Published3.Links.JustRight.isJustRight_iff`: the just right vectors.
* `Published3.Links.JustRight.exists_justRightExcept_iff`: the standard bases whose vectors are just
  right up to one.
-/

open Finset

namespace Published3.Links.JustRight

open Changemaker StandardBasis

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- A coin that is made up of smaller coins is not tight. -/
theorem not_isTight_of_nonempty (h : IsChangemaker σ) {j : Fin (n + 1)}
    (hj : (changeSet σ j).Nonempty) : ¬ IsTight σ j := by
  intro ht
  refine hj.ne_empty ?_
  rw [changeSet, filter_eq_empty_iff.2 fun A hA hs => ?_]
  · rfl
  · have h1 : ∑ i ∈ A, σ i ≤ ∑ i ∈ Iio j, σ i :=
      sum_le_sum_of_subset_of_nonneg (mem_powerset.1 hA) fun i _ _ =>
        ((isChangemaker_iff.2 h).pos i).le
    have h2 : σ j = 1 + ∑ i ∈ Iio j, σ i := ht
    omega

/-- **Just right vectors.** The vector `v_j` of the standard basis is just right exactly when the
coin `j` is made up of the coins `l, …, j - 1` for some `l < j`. -/
theorem isJustRight_iff (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) :
    IsJustRight σ j ↔ ∃ l < (j : ℕ), Greene.Gappy.supports σ j = Ico l j := by
  have hsupp : Greene.Gappy.supports σ j = (changeSet σ j).map Fin.valEmbedding := by
    rw [Greene.Gappy.supports, dif_pos j.2, maxSet_eq]
  constructor
  · rintro ⟨ht, hc⟩
    have hj' := Fin.val_ne_zero_iff.2 hj
    have h1 : (⟨j - 1, by omega⟩ : Fin (n + 1)) ∈ changeSet σ j := by
      rw [← maxSet_eq]
      exact (isChangemaker_iff.2 h).mem_maxSet_of_succ (by simp only; omega) ht
    refine ⟨(changeSet σ j).min' ⟨_, h1⟩, ?_, Finset.ext fun i => ?_⟩
    · exact lt_of_le_of_lt (Fin.le_def.1 (min'_le _ _ h1)) (by simp only; omega)
    · rw [hsupp, mem_map, mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Fin.le_def.1 (min'_le _ _ hi), Greene.lt_of_mem_maxSet (maxSet_eq σ j ▸ hi)⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨i, by omega⟩, hc.out (min'_mem _ ⟨_, h1⟩) h1
          ⟨h2, Fin.le_def.2 (by simp only; omega)⟩, rfl⟩
  · rintro ⟨l, hl, h1⟩
    rw [hsupp] at h1
    have hmem (i : Fin (n + 1)) : i ∈ changeSet σ j ↔ l ≤ i ∧ i < j := by
      rw [← mem_map' Fin.valEmbedding, h1, mem_Ico]
      rfl
    refine ⟨not_isTight_of_nonempty h ⟨⟨l, by omega⟩, (hmem _).2 ⟨le_rfl, hl⟩⟩,
      ⟨fun a ha b hb i hi => ?_⟩⟩
    exact (hmem i).2 ⟨((hmem a).1 ha).1.trans hi.1, hi.2.trans_lt ((hmem b).1 hb).2⟩

/-- **Standard bases that are just right up to one vector.** The supports of the standard basis of a
changemaker are intervals that end before their index, except for the index `t`, exactly when all
vectors with another index are just right. -/
theorem exists_justRightExcept_iff (h : IsChangemaker σ) (t : ℕ) :
    (∃ low, Greene.Tight.JustRightExcept (Greene.Gappy.supports σ) low t n) ↔
      ∀ j : Fin (n + 1), j ≠ 0 → (j : ℕ) ≠ t → IsJustRight σ j := by
  constructor
  · rintro ⟨low, hl⟩ j hj hjt
    exact (isJustRight_iff h hj).2
      ⟨low j, hl j (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hj)) (by omega) hjt⟩
  · intro hR
    have key (j : ℕ) : ∃ l, 1 ≤ j → j ≤ n → j ≠ t →
        l < j ∧ Greene.Gappy.supports σ j = Ico l j := by
      by_cases hj : 1 ≤ j ∧ j ≤ n ∧ j ≠ t
      · have h0 : (⟨j, by omega⟩ : Fin (n + 1)) ≠ 0 := Fin.val_ne_zero_iff.1 (by simp only; omega)
        obtain ⟨l, hl⟩ := (isJustRight_iff h h0).1 (hR _ h0 hj.2.2)
        exact ⟨l, fun _ _ _ => hl⟩
      · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hj⟩
    choose low hlow using key
    exact ⟨low, hlow⟩

end Published3.Links.JustRight
