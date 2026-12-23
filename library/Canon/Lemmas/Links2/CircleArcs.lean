/-
Arcs of given lengths that follow each other around a circle.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Arcs that follow each other around a circle

If the lengths of finitely many arcs add up to the length of a circle, the arcs cover it without
overlap when each starts where the one before it ends.

## Main results

* `CircleArcs.place w i`: the sum of the lengths before the arc `i`.
* `CircleArcs.existsUnique_arc`: each point of the circle lies on exactly one arc.
-/

namespace CircleArcs

open Set

variable {n : ℕ} {w : Fin n → ℝ} {L : ℝ}

/-- The place at which an arc starts if arcs of given widths follow each other. -/
noncomputable def place (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j with j < i, w j

/-- The place at which an arc ends. -/
theorem place_add (i : Fin n) : place w i + w i = ∑ j with j ≤ i, w j := by
  rw [place, add_comm, ← Finset.sum_insert (s := Finset.univ.filter (· < i)) (by simp)]
  exact Finset.sum_congr (Finset.ext fun j => by simp [le_iff_eq_or_lt]) fun _ _ => rfl

/-- An arc ends before the later ones start. -/
theorem place_add_le (hw : ∀ i, 0 < w i) {i j : Fin n} (h : i < j) :
    place w i + w i ≤ place w j := by
  rw [place_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun k _ hk => hk.trans_lt h) fun k _ _ => (hw k).le

/-- An arc lies between zero and the total width. -/
theorem place_mem (hw : ∀ i, 0 < w i) (i : Fin n) :
    0 ≤ place w i ∧ place w i + w i ≤ ∑ j, w j := by
  refine ⟨Finset.sum_nonneg fun k _ => (hw k).le, ?_⟩
  rw [place_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => (hw k).le

/-- Each number below the total width lies in one of the arcs. -/
theorem exists_place {t : ℝ} (h0 : 0 ≤ t) (h1 : t < ∑ j, w j) :
    ∃ i, place w i ≤ t ∧ t < place w i + w i := by
  by_contra! h
  have key : ∀ k ≤ n, ∑ j : Fin n with j.val < k, w j ≤ t := fun k => by
    induction k with
    | zero => exact fun _ => by simpa using h0
    | succ k ih =>
      intro hk
      have h2 := h ⟨k, hk⟩ (ih (by omega))
      rw [place_add] at h2
      refine le_of_eq_of_le ?_ h2
      exact Finset.sum_congr (Finset.ext fun j => by simp [Fin.le_def]) fun _ _ => rfl
  have h3 := key n le_rfl
  rw [Finset.filter_true_of_mem fun j _ => j.isLt] at h3
  exact absurd h1 (not_lt.2 h3)

/-- An arc lies in a period of the circle. -/
theorem place_add_mem (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = L) {i : Fin n} {t : ℝ}
    (ht : t ∈ Ico 0 (w i)) : place w i + t ∈ Ico 0 L := by
  have h := place_mem hw i
  rw [hsum] at h
  exact ⟨by linarith [ht.1, h.1], by linarith [ht.2, h.2]⟩

/-- An arc that starts earlier has a smaller number. -/
theorem lt_of_place_lt (hw : ∀ i, 0 < w i) {i j : Fin n} (h : place w i < place w j) : i < j := by
  by_contra h1
  rcases (not_lt.1 h1).eq_or_lt with rfl | h2
  · exact lt_irrefl _ h
  · linarith [place_add_le hw h2, hw j]

/-- Each point of the circle lies on exactly one of the arcs. -/
theorem existsUnique_arc [Fact (0 < L)] (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = L)
    (x : AddCircle L) : ∃! i, ∃ t ∈ Ico 0 (w i), ((place w i : ℝ) : AddCircle L) + (t : ℝ) = x := by
  obtain ⟨t, ht, rfl⟩ : x ∈ ((↑) : ℝ → AddCircle L) '' Ico 0 (0 + L) := by
    rw [AddCircle.coe_image_Ico_eq]
    exact mem_univ _
  obtain ⟨i, h1, h2⟩ := exists_place (w := w) ht.1 (by rw [hsum]; simpa using ht.2)
  refine ⟨i, ⟨t - place w i, ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · exact congrArg ((↑) : ℝ → AddCircle L) (add_sub_cancel (place w i) t)
  · rintro j ⟨s, hs, e⟩
    have h3 : place w j + s = t := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (by simpa using place_add_mem hw hsum hs) ht).1 e
    rcases lt_trichotomy i j with h | h | h
    · linarith [place_add_le hw h, hs.1]
    · exact h.symm
    · linarith [place_add_le hw h, hs.2]

end CircleArcs
