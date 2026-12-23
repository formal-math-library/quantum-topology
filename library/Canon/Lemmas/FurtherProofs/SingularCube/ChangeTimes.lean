/-
The times of the last changes of a cube as sums of the lengths of cuts.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.CutLengths
import Mathlib.Data.Pi.Interval

/-!
# The times of the last changes

The links between two links of a cube cut the changes between them into earlier and later ones.  If
both links show the last two pictures of each ball, these are all cuts.  So the time of a change is
the sum of the lengths of the cuts before it.

## Main results

* `FurtherProofs.SingularCube.sum_Ioo_changes`: the links in between are the cuts.
* `FurtherProofs.SingularCube.sum_cutLength_changes`: the time of a change.
* `FurtherProofs.SingularCube.sum_cutLength_Ioo`: the time between the first and the last change.
-/

open Finset MeasureTheory

namespace FurtherProofs.SingularCube

/-- Lengths do not change if all times run backwards. -/
private theorem cutLength_neg {E : Type} [Fintype E] (A B : Finset E) (τ : E → ℝ) :
    cutLength A B (-τ) = cutLength B A τ := by
  have h1 (A : Finset E) (t : E → ℝ) : ⨅ i : A, -t i = -⨆ i : A, t i := by
    rw [iInf, Real.sInf_def]
    congr 2
    ext
    simp
  rw [cutLength, ← integral_neg_eq_self, cutLength]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine congrArg₂ (· * ·) (ContDiffBump.normed_neg _ y) (congrArg (max 0) ?_)
  have h2 (i : E) : (-τ) i - (-y) i = -(τ i - y i) := by
    simp only [Pi.neg_apply]
    ring
  have h3 := h1 A fun i => -(τ i - y i)
  simp only [neg_neg] at h3
  simp only [h2]
  rw [h1 B fun i => τ i - y i, h3]
  ring

variable {N m : ℕ} {v u : Fin N → Fin (m + 1)} (hv : ∀ k, (v k : ℕ) ≤ 1) (huv : u ≤ v)
include hv huv

/-- **The links between two links** are the cuts of the changes between them. -/
theorem sum_Ioo_changes {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin N × Fin m) → Finset (Fin N × Fin m) → M) :
    ∑ w ∈ Ioo u v, F (changes v w) (changes w u) =
      ∑ A ∈ (changes v u).ssubsets with A.Nonempty, F A (changes v u \ A) := by
  have h0 {k : Fin N} {j : Fin m} (h : (k, j) ∈ changes v u) :
      (u k : ℕ) = 0 ∧ (j : ℕ) = 0 ∧ (v k : ℕ) = 1 := by
    have h1 := mem_changes.1 h
    have h2 := hv k
    simp only at h1
    omega
  refine sum_nbij (fun w => changes v w) (fun w hw => ?_) (fun w hw w' hw' h => ?_)
    (fun A hA => ?_) fun w hw => ?_
  · obtain ⟨huw, hwv⟩ := mem_Ioo.1 hw
    have h1 := isCut_changes huw hwv
    obtain ⟨x, hx⟩ := h1.nonempty_right
    exact mem_filter.2 ⟨mem_ssubsets.2 ⟨h1.union_eq ▸ subset_union_left, fun h =>
      disjoint_right.1 h1.disjoint hx (h (h1.union_eq ▸ mem_union_right _ hx))⟩, h1.nonempty_left⟩
  · have hw := (mem_Ioo.1 hw).2.le
    have hw' := (mem_Ioo.1 hw').2.le
    refine funext fun k => Fin.ext ?_
    have h2 := hv k
    have h3 : (w k : ℕ) ≤ v k := hw k
    have h4 : (w' k : ℕ) ≤ v k := hw' k
    by_contra h5
    have h1 := Finset.ext_iff.1 h (k, ⟨0, by omega⟩)
    simp only [mem_changes] at h1
    omega
  · obtain ⟨hA, hA'⟩ := mem_filter.1 hA
    have hA := mem_ssubsets.1 hA
    obtain ⟨⟨i, j⟩, hi, hiA⟩ := exists_of_ssubset hA
    obtain ⟨⟨i', j'⟩, hi'⟩ := hA'
    have h1 {k : Fin N} {j' : Fin m} (h : (k, j') ∈ changes v u) : j' = j :=
      Fin.ext ((h0 h).2.1.trans (h0 hi).2.1.symm)
    classical
    let w (k : Fin N) : Fin (m + 1) := if (k, j) ∈ A then 0 else v k
    have hw {k : Fin N} (h : (k, j) ∈ A) : (w k : ℕ) = 0 := by simp [w, h]
    have hw' {k : Fin N} (h : (k, j) ∉ A) : w k = v k := if_neg h
    refine ⟨w, mem_Ioo.2 ⟨Pi.lt_def.2 ⟨fun k => ?_, i, ?_⟩, Pi.lt_def.2 ⟨fun k => ?_, i', ?_⟩⟩, ?_⟩
    · by_cases h : (k, j) ∈ A
      · exact Fin.le_def.2 ((h0 (hA.1 h)).1.trans_le (Nat.zero_le _))
      · exact (huv k).trans_eq (hw' h).symm
    · rw [hw' hiA, Fin.lt_def, (h0 hi).1, (h0 hi).2.2]
      exact one_pos
    · by_cases h : (k, j) ∈ A
      · exact Fin.le_def.2 ((hw h).trans_le (Nat.zero_le _))
      · exact (hw' h).le
    · obtain rfl := h1 (hA.1 hi')
      rw [Fin.lt_def, hw hi', (h0 (hA.1 hi')).2.2]
      exact one_pos
    · ext ⟨k, j'⟩
      have h2 := hv k
      rw [mem_changes]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only at h
        by_contra h3
        by_cases h4 : (k, j) ∈ A
        · obtain ⟨-, h5, h6⟩ := h0 (hA.1 h4)
          exact h3 ((Fin.ext (by omega) : j' = j) ▸ h4)
        · rw [hw' h4] at h
          omega
      · obtain rfl := h1 (hA.1 h)
        obtain ⟨-, h5, h6⟩ := h0 (hA.1 h)
        simp only [hw h, h5, h6]
        omega
  · obtain ⟨huw, hwv⟩ := mem_Ioo.1 hw
    have h1 := isCut_changes huw hwv
    rw [← h1.union_eq, union_sdiff_cancel_left h1.disjoint]

/-- **The time of a change** is the sum of the lengths of the cuts before it, up to the smooth
minimum of all times. -/
theorem sum_cutLength_changes {x : Fin N × Fin m} (hx : x ∈ changes v u) (l : Fin N × Fin m → ℝ) :
    ∑ w ∈ Ioo u v with 0 < w x.1, cutLength (changes v w) (changes w u) l =
      l x + softMax (changes v u) (-l) := by
  classical
  rw [← sum_cutLength hx, sum_filter]
  refine (sum_congr rfl fun w hw => if_congr ?_ rfl rfl).trans ((sum_Ioo_changes hv huv fun A B =>
    if x ∉ A then cutLength A B l else 0).trans ?_)
  · have h1 := mem_changes.1 hx
    have h2 := hv x.1
    rw [mem_changes, Fin.lt_def, Fin.val_zero]
    omega
  · rw [← sum_filter, filter_filter]
    refine sum_congr (ext fun A => ?_) fun _ _ => rfl
    rw [mem_filter, mem_filter, mem_ssubsets, mem_powerset, and_comm (a := A.Nonempty)]
    exact and_congr_left fun h => ⟨fun h => h.1, fun hA => ⟨hA, fun h' => h.1 (h' hx)⟩⟩

omit huv in
/-- **The lengths of all cuts** are together the time between the first and the last change. -/
theorem sum_cutLength_Ioo (h : u < v) (l : Fin N × Fin m → ℝ) :
    ∑ w ∈ Ioo u v, cutLength (changes v w) (changes w u) l =
      softMax (changes v u) l + softMax (changes v u) (-l) := by
  classical
  obtain ⟨x, hx⟩ := changes_nonempty h
  have h1 := sum_cutLength hx (-l)
  rw [neg_neg, Pi.neg_apply] at h1
  have h2 := sum_cutLength hx l
  have h3 {A} (hA : A ⊆ changes v u) : changes v u \ (changes v u \ A) = A := by
    rw [sdiff_sdiff_right_self, inf_eq_inter, inter_eq_right.2 hA]
  rw [sum_Ioo_changes hv h.le fun A B => cutLength A B l, ← sum_filter_add_sum_filter_not _
    (x ∉ ·), filter_filter, filter_filter]
  have h4 : ∑ A ∈ (changes v u).ssubsets with A.Nonempty ∧ ¬x ∉ A,
      cutLength A (changes v u \ A) l = ∑ A ∈ (changes v u).powerset with x ∉ A ∧ A.Nonempty,
        cutLength A (changes v u \ A) (-l) := by
    refine sum_nbij' (changes v u \ ·) (changes v u \ ·) (fun A hA => ?_) (fun A hA => ?_)
      (fun A hA => ?_) (fun A hA => ?_) fun A hA => ?_
    · obtain ⟨hA, -, hxA⟩ := mem_filter.1 hA
      obtain ⟨i, hi, hiA⟩ := exists_of_ssubset (mem_ssubsets.1 hA)
      exact mem_filter.2 ⟨mem_powerset.2 sdiff_subset, fun h => hxA (mem_sdiff.1 h).2, i,
        mem_sdiff.2 ⟨hi, hiA⟩⟩
    · obtain ⟨hA, hxA, i, hi⟩ := mem_filter.1 hA
      have hA := mem_powerset.1 hA
      exact mem_filter.2 ⟨mem_ssubsets.2 ⟨sdiff_subset, fun h => (mem_sdiff.1 (h (hA hi))).2 hi⟩,
        ⟨x, mem_sdiff.2 ⟨hx, hxA⟩⟩, fun h => h (mem_sdiff.2 ⟨hx, hxA⟩)⟩
    · exact h3 (mem_ssubsets.1 (mem_filter.1 hA).1).1
    · exact h3 (mem_powerset.1 (mem_filter.1 hA).1)
    · rw [h3 (mem_ssubsets.1 (mem_filter.1 hA).1).1, cutLength_neg]
  have h5 : {A ∈ (changes v u).ssubsets | A.Nonempty ∧ x ∉ A} =
      {A ∈ (changes v u).powerset | x ∉ A ∧ A.Nonempty} := by
    ext A
    rw [mem_filter, mem_filter, mem_ssubsets, mem_powerset, and_comm (a := A.Nonempty)]
    exact and_congr_left fun h => ⟨fun h => h.1, fun hA => ⟨hA, fun h' => h.1 (h' hx)⟩⟩
  rw [h4, h5, h1, h2]
  ring

end FurtherProofs.SingularCube
