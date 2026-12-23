/-
Standard bases with one gappy vector.
-/
import Canon.Lemmas.Links3.Changemaker.LargestChange
import Canon.Lemmas.Links3.Changemaker.RunVector
import Canon.Lemmas.Links3.Proofs.Changemaker.GappyVector
import Canon.Published3.Changemaker.ReportedNorms

/-!
# Standard bases with one gappy vector

The proofs describe a standard basis with one gappy and no tight vector by the supports of its
vectors: there are numbers `g`, `k` and `j` and a function `low`, so that the gappy vector is
`-e_g + e_{g-1} + ⋯ + e_j + e_k`, and the vector with another index `i` is
`-eᵢ + eᵢ₋₁ + ⋯ + e_{low i}`.  This file says what that means officially.

## Main results

* `Published3.Links.OneGap.isGappyWith`: the gappy vector.
* `Published3.Links.OneGap.standardVector_eq`: the other vectors.
* `Published3.Links.OneGap.hasOneGap_iff`: the two together are the description of the proofs.
* `Published3.Links.OneGap.isReportedBy_iff`: a list of norms reports the basis exactly when it
  contains the norms `i - low i + 1`.
-/

open Finset Matrix Greene.Gappy

namespace Published3.Links.OneGap

open Changemaker

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g : Fin (n + 1)} {k j : ℕ}
  (hσ : IsChangemaker σ) (h : HasOneGap (supports σ) low g k j n)

/-- The support of a vector is the set of smaller coins that make up the coin. -/
theorem mem_changeSet_iff {a i : Fin (n + 1)} : a ∈ changeSet σ i ↔ (a : ℕ) ∈ supports σ i := by
  rw [mem_supports, GappyVector.changeSet_eq]

include hσ in
/-- A vector with a non-empty support is not tight. -/
theorem not_isTight {i : Fin (n + 1)} {a : ℕ} (ha : a ∈ supports σ i) : ¬ IsTight σ i := by
  intro hi
  rw [supports, dif_pos i.isLt, GappyVector.maxSet_eq_empty hσ hi] at ha
  simp at ha

section

include h

/-- The change of the coins other than the gappy one consists of consecutive coins. -/
theorem mem_changeSet_iff_of_ne {i : Fin (n + 1)} (h0 : i ≠ 0) (hg : i ≠ g) (a : Fin (n + 1)) :
    a ∈ changeSet σ i ↔ low i ≤ a ∧ a < i := by
  obtain ⟨-, h1⟩ := h.2.2.2.2.2 i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h0)) i.is_le
    (Fin.val_ne_iff.2 hg)
  rw [mem_changeSet_iff, h1, mem_Ico, Fin.lt_def]

/-- The support of such a vector begins below its index. -/
theorem low_lt {i : Fin (n + 1)} (h0 : i ≠ 0) (hg : i ≠ g) : low i < i :=
  (h.2.2.2.2.2 i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h0)) i.is_le
    (Fin.val_ne_iff.2 hg)).1

end

section

include hσ h

/-- **The gappy vector.** -/
theorem isGappyWith : IsGappyWith σ g k j where
  lt_left := h.2.2.1
  lt_right := h.2.2.2.1
  standardVector_apply i := by
    obtain ⟨-, -, -, -, hs, -⟩ := h
    have hg : ¬ IsTight σ g := not_isTight hσ (a := k) (hs ▸ mem_insert_self _ _)
    rw [standardVector_apply hσ hg]
    refine if_congr Iff.rfl rfl (if_congr ?_ rfl rfl)
    rw [mem_changeSet_iff, hs, mem_insert, mem_Ico, Fin.lt_def]

/-- The other vectors are just right. -/
theorem isJustRight {i : Fin (n + 1)} (h0 : i ≠ 0) (hg : i ≠ g) : IsJustRight σ i := by
  have h1 := low_lt h h0 hg
  refine ⟨not_isTight hσ (mem_changeSet_iff.1 ((mem_changeSet_iff_of_ne h h0 hg
    ⟨low i, h1.trans i.isLt⟩).2 ⟨le_rfl, h1⟩)), ⟨fun a ha b hb c hc => ?_⟩⟩
  rw [mem_coe, mem_changeSet_iff_of_ne h h0 hg] at ha hb ⊢
  exact ⟨ha.1.trans hc.1, hc.2.trans_lt hb.2⟩

/-- **The other vectors** are `-eᵢ + eᵢ₋₁ + ⋯ + e_{low i}`. -/
theorem standardVector_eq {i : Fin (n + 1)} (h0 : i ≠ 0) (hg : i ≠ g) :
    ∃ l < i, (l : ℕ) = low i ∧ standardVector σ i = runVector l i := by
  have h1 := low_lt h h0 hg
  refine ⟨⟨low i, h1.trans i.isLt⟩, h1, rfl, ?_⟩
  rw [standardVector, if_neg (isJustRight hσ h h0 hg).1, runVector]
  congr 2
  ext a
  rw [mem_changeSet_iff_of_ne h h0 hg, mem_Ico]
  rfl

/-- The norms of the other vectors. -/
theorem norm_eq {i : Fin (n + 1)} (h0 : i ≠ 0) (hg : i ≠ g) :
    standardVector σ i ⬝ᵥ standardVector σ i = (i : ℤ) - low i + 1 := by
  obtain ⟨l, hl, h1, h2⟩ := standardVector_eq hσ h h0 hg
  rw [h2, runVector_dotProduct_self hl, h1]

/-- **Reported norms.**  A list of norms reports the other vectors exactly when the number that it
has for the index `i`, or `2` if it has none, is `i - low i + 1`. -/
theorem isReportedBy_iff (l : List (ℕ × ℕ)) : IsReportedBy σ {g} l ↔
    ∀ i : ℕ, 1 ≤ i → i ≤ n → i ≠ g → low i + (l.lookup i).getD 2 = i + 1 := by
  constructor
  · intro H i hi hin hig
    have h0 : (⟨i, by omega⟩ : Fin (n + 1)) ≠ 0 := Fin.val_ne_zero_iff.1 (by simp only; omega)
    have hg : (⟨i, by omega⟩ : Fin (n + 1)) ≠ g := Fin.val_ne_iff.1 hig
    have h1 := (H _ h0 (by rwa [mem_singleton])).2
    have h2 := low_lt h h0 hg
    rw [norm_eq hσ h h0 hg] at h1
    simp only at h1 h2
    omega
  · intro H i h0 hg
    rw [mem_singleton] at hg
    refine ⟨isJustRight hσ h h0 hg, ?_⟩
    have h1 := H i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h0)) i.is_le
      (Fin.val_ne_iff.2 hg)
    rw [norm_eq hσ h h0 hg]
    omega

end

/-- The first coefficient of a tight vector is `2`. -/
private theorem standardVector_zero {i : Fin (n + 1)} (h0 : i ≠ 0) (hi : IsTight σ i) :
    standardVector σ i 0 = 2 := by
  have h1 : (0 : Fin (n + 1)) ∉ Ioo 0 i := by simp
  rw [standardVector, if_pos hi]
  simp [Pi.single_apply, h0.symm, h1]

/-- The support of a vector that is not tight, by its coefficients. -/
private theorem supports_eq_of_forall (hσ : IsChangemaker σ) {i : Fin (n + 1)}
    (hi : ¬ IsTight σ i) {s : Finset ℕ} (hs : ∀ a ∈ s, a < (i : ℕ))
    (h : ∀ a, a ≠ i → (standardVector σ i a = 1 ↔ (a : ℕ) ∈ s)) : supports σ i = s := by
  have h1 : ∀ a : Fin (n + 1), a ∈ changeSet σ i → a < i := fun a ha =>
    mem_Iio.1 ((changeSet_spec hσ hi).1 ha)
  ext a
  constructor
  · intro ha
    have hn : a < n + 1 := by
      rw [supports, dif_pos i.isLt, mem_map] at ha
      obtain ⟨b, -, rfl⟩ := ha
      exact b.isLt
    have h2 : (⟨a, hn⟩ : Fin (n + 1)) ∈ changeSet σ i := mem_changeSet_iff.2 ha
    refine (h ⟨a, hn⟩ (h1 _ h2).ne).1 ?_
    rw [standardVector_apply hσ hi, if_neg (h1 _ h2).ne, if_pos h2]
  · intro ha
    have hn : a < n + 1 := (hs a ha).trans i.isLt
    have h2 : (⟨a, hn⟩ : Fin (n + 1)) ≠ i := Fin.ne_of_val_ne (hs a ha).ne
    have h3 := (h ⟨a, hn⟩ h2).2 ha
    rw [standardVector_apply hσ hi, if_neg h2] at h3
    exact mem_changeSet_iff.1 (by_contra fun h4 => zero_ne_one ((if_neg h4).symm.trans h3))

/-- **One gappy vector.**  The supports of a standard basis have one gap exactly when the vector
`v_g` is `-e_g + e_{g-1} + ⋯ + e_j + e_k` with `1 ≤ k` and every other vector `vᵢ` is
`-eᵢ + eᵢ₋₁ + ⋯ + e_{low i}`. -/
theorem hasOneGap_iff (hσ : IsChangemaker σ) : HasOneGap (supports σ) low g k j n ↔
    1 ≤ k ∧ IsGappyWith σ g k j ∧ ∀ i, i ≠ 0 → i ≠ g →
      ∃ l < i, (l : ℕ) = low i ∧ standardVector σ i = runVector l i := by
  refine ⟨fun h => ⟨h.2.1, isGappyWith hσ h, fun i => standardVector_eq hσ h⟩,
    fun ⟨hk, hg, hr⟩ => ⟨g.is_le, hk, hg.lt_left, hg.lt_right, ?_, fun i h1 hi hig => ?_⟩⟩
  · have h0 : g ≠ 0 := Fin.val_ne_zero_iff.1 (Nat.ne_zero_of_lt hg.lt_right)
    have ht : ¬ IsTight σ g := fun ht => by
      have h2 := hg.standardVector_apply 0
      rw [standardVector_zero h0 ht, if_neg h0.symm] at h2
      split_ifs at h2 <;> omega
    refine supports_eq_of_forall hσ ht (fun a ha => ?_) fun a ha => ?_
    · have := hg.lt_left
      have := hg.lt_right
      rw [mem_insert, mem_Ico] at ha
      omega
    · rw [hg.standardVector_apply, if_neg ha, mem_insert, mem_Ico]
      exact ⟨fun h2 => by_contra fun h3 => zero_ne_one ((if_neg h3).symm.trans h2),
        fun h2 => if_pos h2⟩
  · obtain ⟨l, hl, hl1, hl2⟩ := hr ⟨i, by omega⟩ (Fin.val_ne_zero_iff.1 (by simp only; omega))
      (Fin.val_ne_iff.1 hig)
    have h2 : ∀ a : Fin (n + 1), a ≠ ⟨i, by omega⟩ →
        (standardVector σ ⟨i, by omega⟩ a = 1 ↔ (a : ℕ) ∈ Ico (low i) i) := fun a ha => by
      have h3 : a ∈ Ico l ⟨i, by omega⟩ ↔ (a : ℕ) ∈ Ico (low i) i := by
        rw [mem_Ico, mem_Ico, Fin.le_def, Fin.lt_def, hl1]
      rw [hl2, runVector_apply, if_neg ha, sub_zero, ← h3]
      exact ⟨fun h2 => by_contra fun h3 => zero_ne_one ((if_neg h3).symm.trans h2),
        fun h2 => if_pos h2⟩
    have ht : ¬ IsTight σ ⟨i, by omega⟩ := fun ht => by
      have h3 := standardVector_zero (Fin.val_ne_zero_iff.1 (by simp only; omega)) ht
      rw [hl2, runVector_apply] at h3
      split_ifs at h3 <;> omega
    exact ⟨hl1 ▸ hl, supports_eq_of_forall hσ ht (fun a ha => (mem_Ico.1 ha).2) h2⟩

end Published3.Links.OneGap
