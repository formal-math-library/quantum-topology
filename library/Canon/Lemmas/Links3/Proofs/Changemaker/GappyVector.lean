/-
Gappy vectors of the standard basis of a changemaker, given by their supports.
-/
import Canon.Lemmas.Greene.Gappy.Bridge
import Canon.Lemmas.Greene.Gappy.OneGap
import Canon.Published3.Changemaker.StandardBasis

/-!
# Gappy vectors

The proofs record the vectors of the standard basis of a changemaker `σ` by their supports
`Greene.Gappy.supports σ j ⊆ {0, …, j - 1}`.  The vector with the index `j` is gappy in their sense
exactly when it is officially.

## Main statement

* `Published3.Links.GappyVector.isGappyAt_iff`
-/

open Finset

namespace Published3.Links.GappyVector

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The entries of a changemaker are positive. -/
theorem pos (hσ : IsChangemaker σ) (i : Fin (n + 1)) : 0 < σ i :=
  zero_lt_one.trans_le (hσ.zero_eq ▸ hσ.monotone (Fin.zero_le i))

/-- No entry of a changemaker exceeds one more than the sum of the entries before it. -/
theorem isChangemaker (hσ : IsChangemaker σ) : Greene.IsChangemaker σ where
  zero_eq := hσ.zero_eq
  monotone := hσ.monotone
  le_one_add j _ := by
    by_contra! h
    obtain ⟨A, hA⟩ := hσ.exists_sum_eq (1 + ∑ i ∈ Iio j, σ i)
      (add_nonneg zero_le_one (sum_nonneg fun i _ => (pos hσ i).le))
      (h.le.trans (single_le_sum (fun i _ => (pos hσ i).le) (mem_univ j)))
    have h1 : A ⊆ Iio j := fun i hi => mem_Iio.2 <| by
      by_contra! hij
      have := single_le_sum (f := σ) (fun i _ => (pos hσ i).le) hi
      have := hσ.monotone hij
      omega
    have := sum_le_sum_of_subset_of_nonneg h1 fun i _ _ => (pos hσ i).le
    omega

/-- The largest set of smaller coins. -/
theorem changeSet_eq (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    Changemaker.changeSet σ j = Greene.maxSet σ j := by
  have key : ∀ s : Finset (Finset (Fin (n + 1))),
      s.sup toColex = (s.image toColex).max.unbotD ⊥ := fun s => by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rfl
    · rw [← coe_max' (hs.image _), WithBot.unbotD_coe, max'_eq_sup', sup'_eq_sup, sup_image]
      rfl
  exact congrArg ofColex (key _)

/-- A tight coin is not made up of smaller ones. -/
theorem maxSet_eq_empty (hσ : IsChangemaker σ) {j : Fin (n + 1)} (hj : Changemaker.IsTight σ j) :
    Greene.maxSet σ j = ∅ := by
  have h : Greene.changeSets σ j = ∅ := filter_eq_empty_iff.2 fun A hA h => by
    have h1 := sum_le_sum_of_subset_of_nonneg (mem_powerset.1 hA) fun i _ _ => (pos hσ i).le
    rw [h, hj] at h1
    omega
  rw [Greene.maxSet, h]
  rfl

/-- **Gappy vectors.**  The vector with the index `j` of the standard basis of a changemaker is
gappy in the sense of the proofs exactly when it is officially. -/
theorem isGappyAt_iff (hσ : IsChangemaker σ) (j : Fin (n + 1)) :
    Greene.Gappy.IsGappyAt (Greene.Gappy.supports σ) j ↔ Changemaker.IsGappy σ j := by
  have hlt : ∀ i ∈ Greene.Gappy.supports σ j, ∃ k : Fin (n + 1), (k : ℕ) = i ∧
      k ∈ Greene.maxSet σ j := fun i hi => by
    rw [Greene.Gappy.supports, dif_pos j.isLt] at hi
    obtain ⟨k, hk, hki⟩ := mem_map.1 hi
    exact ⟨k, hki, hk⟩
  rw [Changemaker.IsGappy, changeSet_eq]
  constructor
  · rintro ⟨i, hi, hij, hi'⟩
    obtain ⟨k, rfl, hk⟩ := hlt i hi
    have ht : ¬ Changemaker.IsTight σ j := fun ht => by
      rw [maxSet_eq_empty hσ ht] at hk
      exact notMem_empty k hk
    refine ⟨ht, fun h => hi' ?_⟩
    have hp : (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)) ∈ Greene.maxSet σ j :=
      (isChangemaker hσ).mem_maxSet_of_succ (by simp only; omega) ht
    exact Greene.Gappy.mem_supports (i := ⟨k + 1, by omega⟩).2
      (h.out hk hp ⟨Fin.le_def.2 (Nat.le_succ _), Fin.le_def.2 (by simp only; omega)⟩)
  · rintro ⟨-, h⟩
    by_contra hg
    refine h ⟨fun x hx z hz y hy => ?_⟩
    have hzj : z < j := Greene.lt_of_mem_maxSet hz
    have h1 := Fin.le_def.1 hy.1
    have h2 := Fin.le_def.1 hy.2
    have h3 := Fin.lt_def.1 hzj
    refine Greene.Gappy.mem_supports.1 (Greene.Gappy.mem_of_no_gap (q := j - 1)
      (Greene.Gappy.mem_supports.2 hx) (by omega) (fun w _ hw hws => ?_) y h1 (by omega))
    by_contra hne
    exact hg ⟨w, hws, by omega, hne⟩

end Published3.Links.GappyVector
