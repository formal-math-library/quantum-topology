import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SchurSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.SchurCocycles

/-!
# Partitions in rectangles and the maps of the letters

The map of a letter takes the product of Schur classes of some partitions to the one where the parts
for this letter are smaller by one, with a new part zero. We show that this is a bijection from the
partitions in the rectangles of a level without a part zero to those in the rectangles of the next
level with a part zero.

## Main results

* `FurtherNotions.WebsterWilliamson.lowerParts_mem_boxes`
* `FurtherNotions.WebsterWilliamson.lowerParts_injective`
* `FurtherNotions.WebsterWilliamson.exists_lowerParts_eq`
-/

namespace FurtherNotions.WebsterWilliamson

variable {ι : Type} {A B r : ι → ℕ} {d : ℕ} {t : ι}

theorem antitone_lowerParts [DecidableEq ι] {ν : ∀ t, Fin (A t) → ℕ} (hν : ∀ t, Antitone (ν t))
    (s : ι) : Antitone (lowerParts t B ν s) := fun i j hij ↦ by
  by_cases hj : (j : ℕ) < A s
  · rw [lowerParts, lowerParts, dif_pos hj, dif_pos (lt_of_le_of_lt (Fin.le_def.1 hij) hj)]
    exact Nat.sub_le_sub_right (hν s (Fin.mk_le_mk.2 hij)) _
  · rw [lowerParts, dif_neg hj]
    exact Nat.zero_le _

variable (ht : B t = A t + 1) (hs : ∀ s ≠ t, A s = B s)

include ht hs

theorem le_of_eq_add_one (s : ι) : A s ≤ B s := by
  obtain rfl | h := eq_or_ne s t
  · exact ht ▸ Nat.le_succ _
  · exact (hs s h).le

variable [DecidableEq ι]

/-- The parts for the next level of a letter are in the rectangles of this level. -/
theorem lowerParts_mem_boxes [Fintype ι] {ν : ∀ t, Fin (A t) → ℕ} {d' : ℕ} (hν : ν ∈ boxes A r d)
    (hν' : ∀ i, ν t i ≠ 0) (hr : r t ≠ 0) (hd : d' + 2 * A t = d) :
    lowerParts t B ν ∈ boxes B r d' := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_boxes.1 hν
  refine mem_boxes.2 ⟨fun s i ↦ ?_, antitone_lowerParts h₂, ?_⟩
  · by_cases hi : (i : ℕ) < A s
    · rw [lowerParts, dif_pos hi]
      have := h₁ s ⟨i, hi⟩
      obtain rfl | hst := eq_or_ne s t
      · have := hν' ⟨i, hi⟩
        rw [if_pos rfl]
        omega
      · have := hs s hst
        omega
    · rw [lowerParts, dif_neg hi]
      obtain rfl : s = t := by
        by_contra h
        exact hi (i.isLt.trans_eq (hs s h).symm)
      obtain h | h := Nat.eq_zero_or_pos (A s)
      · omega
      · have := h₁ s ⟨0, h⟩
        have := hν' ⟨0, h⟩
        omega
  · have := sum_lowerParts_add (le_of_eq_add_one ht hs) hν'
    omega

/-- Partitions without a part zero are determined by the parts for the next level. -/
theorem lowerParts_injective {ν ν' : ∀ t, Fin (A t) → ℕ} (hν : ∀ i, ν t i ≠ 0)
    (hν' : ∀ i, ν' t i ≠ 0) (h : lowerParts t B ν = lowerParts t B ν') : ν = ν' := by
  funext s i
  have h₁ := congrFun (congrFun h s) (i.castLE (le_of_eq_add_one ht hs s))
  have h₂ : ν s i - (if s = t then 1 else 0) = ν' s i - if s = t then 1 else 0 :=
    (dif_pos i.isLt).symm.trans (h₁.trans (dif_pos i.isLt))
  split_ifs at h₂ with hst
  · subst hst
    have := hν i
    have := hν' i
    omega
  · exact h₂

/-- Partitions with a part zero are the parts for the next level of other partitions. -/
theorem exists_lowerParts_eq {ν : ∀ t, Fin (B t) → ℕ} (hν : ∀ t, Antitone (ν t)) {i : Fin (B t)}
    (hi : ν t i = 0) : ∃ μ : ∀ t, Fin (A t) → ℕ, (∀ t, Antitone (μ t)) ∧ (∀ i, μ t i ≠ 0) ∧
      lowerParts t B μ = ν := by
  refine ⟨fun s i ↦ ν s (i.castLE (le_of_eq_add_one ht hs s)) + if s = t then 1 else 0,
    fun s i j hij ↦ Nat.add_le_add_right (hν s hij) _, fun i ↦ by simp, ?_⟩
  funext s j
  by_cases hj : (j : ℕ) < A s
  · exact (dif_pos hj).trans (Nat.add_sub_cancel _ _)
  · refine (dif_neg hj).trans ?_
    obtain rfl : s = t := by
      by_contra h
      exact hj (j.isLt.trans_eq (hs s h).symm)
    exact (Nat.eq_zero_of_le_zero ((hν s (Fin.le_def.2 (by omega))).trans_eq hi)).symm

end FurtherNotions.WebsterWilliamson
