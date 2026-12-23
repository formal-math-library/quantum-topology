/-
The order of the strands at a level of a sweep.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The order of the strands at a level

Two segments that pass a height have different abscissas there, so their order at the levels
between two end points does not change; across an end point the segments that pass it keep their
order, and those at it stand between those on its left and those on its right.

## Main results

* `GlFoam.PlaneWeb.abscissa_ne`: passing segments do not meet.
* `GlFoam.PlaneWeb.abscissa_lt_of_lt`: the order does not change without a meeting.
* `GlFoam.PlaneWeb.IsSweep.mem_crossing_iff`: the segments just below and just above an end point.
* `GlFoam.PlaneWeb.sum_signedThickness_lowerEnds`: what reaches an end point from below goes up.
-/

namespace GlFoam

namespace PlaneWeb

variable {Γ : PlaneWeb} {ε : ℝ}

/-- The end points are those of the segments. -/
theorem mem_points_iff {p : ℝ × ℝ} : p ∈ Γ.points ↔ ∃ e, Γ.tail e = p ∨ Γ.head e = p := by
  simp [points, exists_or]

/-- The start of a segment is an end point. -/
theorem tail_mem_points (e : Fin Γ.numEdges) : Γ.tail e ∈ Γ.points :=
  mem_points_iff.2 ⟨e, Or.inl rfl⟩

/-- The end of a segment is an end point. -/
theorem head_mem_points (e : Fin Γ.numEdges) : Γ.head e ∈ Γ.points :=
  mem_points_iff.2 ⟨e, Or.inr rfl⟩

/-- The segments that pass a height, by the heights of their ends. -/
theorem mem_crossing {c : ℝ} {e : Fin Γ.numEdges} :
    e ∈ Γ.crossing ε c ↔ level ε (Γ.tail e) < c ∧ c < level ε (Γ.head e) ∨
      level ε (Γ.head e) < c ∧ c < level ε (Γ.tail e) := by
  simp [crossing]

/-- The segments that go up from a point. -/
theorem mem_upperEnds {p : ℝ × ℝ} {e : Fin Γ.numEdges} :
    e ∈ Γ.upperEnds ε p ↔ Γ.tail e = p ∧ level ε p < level ε (Γ.head e) ∨
      Γ.head e = p ∧ level ε p < level ε (Γ.tail e) := by
  simp [upperEnds]

/-- The segments that go down from a point. -/
theorem mem_lowerEnds {p : ℝ × ℝ} {e : Fin Γ.numEdges} :
    e ∈ Γ.lowerEnds ε p ↔ Γ.tail e = p ∧ level ε (Γ.head e) < level ε p ∨
      Γ.head e = p ∧ level ε (Γ.tail e) < level ε p := by
  simp [lowerEnds]

/-- The ends of a segment have different heights. -/
theorem IsSweep.level_ne (h : Γ.IsSweep ε) (e : Fin Γ.numEdges) :
    level ε (Γ.tail e) ≠ level ε (Γ.head e) := fun he =>
  Γ.tail_ne_head e (h.injOn (tail_mem_points e) (head_mem_points e) he)

/-- The abscissa is affine in the height. -/
theorem abscissa_eq_add (c d : ℝ) (e : Fin Γ.numEdges) :
    Γ.abscissa ε d e = Γ.abscissa ε c e + (d - c) * Γ.slope ε e := by
  simp only [abscissa]
  ring

/-- At the height of an end of a segment the abscissa is that of the end. -/
theorem IsSweep.abscissa_end (h : Γ.IsSweep ε) {p : ℝ × ℝ} {e : Fin Γ.numEdges}
    (hp : Γ.tail e = p ∨ Γ.head e = p) : Γ.abscissa ε (level ε p) e = p.1 := by
  have h' := sub_ne_zero.2 (h.level_ne e).symm
  rcases hp with rfl | rfl
  · simp [abscissa]
  · simp only [abscissa, slope]
    field_simp
    ring

/-- The point of a segment at a height between those of its ends. -/
theorem IsSweep.mem_segment (h : Γ.IsSweep ε) {c : ℝ} {e : Fin Γ.numEdges}
    (hc : c ∈ Set.uIcc (level ε (Γ.tail e)) (level ε (Γ.head e))) :
    (Γ.abscissa ε c e, c + ε * Γ.abscissa ε c e) ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  have h' := sub_ne_zero.2 (h.level_ne e).symm
  set t := (c - level ε (Γ.tail e)) / (level ε (Γ.head e) - level ε (Γ.tail e)) with ht
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by
    rcases lt_or_gt_of_ne (h.level_ne e) with hlt | hlt
    · rw [Set.uIcc_of_le hlt.le] at hc
      exact ⟨div_nonneg (sub_nonneg.2 hc.1) (sub_pos.2 hlt).le,
        (div_le_one (sub_pos.2 hlt)).2 (by linarith [hc.2])⟩
    · rw [Set.uIcc_of_ge hlt.le] at hc
      exact ⟨div_nonneg_of_nonpos (sub_nonpos.2 hc.2) (sub_neg.2 hlt).le,
        (div_le_one_of_neg (sub_neg.2 hlt)).2 (by linarith [hc.1])⟩
  refine ⟨1 - t, t, by linarith, ht01.1, by ring, Prod.ext ?_ ?_⟩
  · simp only [abscissa, slope, Prod.fst_add, Prod.smul_fst, smul_eq_mul, ht]
    field_simp
    ring
  · have hc' : c = level ε (Γ.tail e) + t * (level ε (Γ.head e) - level ε (Γ.tail e)) := by
      rw [ht, div_mul_cancel₀ _ h']
      ring
    simp only [abscissa, slope, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hc']
    field_simp
    simp only [level]
    ring

/-- A segment that passes a height meets no other segment there. -/
theorem abscissa_ne (h : Γ.IsSweep ε) {c : ℝ} {e e' : Fin Γ.numEdges} (hne : e ≠ e')
    (he : e ∈ Γ.crossing ε c)
    (he' : c ∈ Set.uIcc (level ε (Γ.tail e')) (level ε (Γ.head e'))) :
    Γ.abscissa ε c e ≠ Γ.abscissa ε c e' := fun heq => by
  have hc : c ∈ Set.uIcc (level ε (Γ.tail e)) (level ε (Γ.head e)) := by
    rcases mem_crossing.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Set.mem_uIcc_of_le h₁.le h₂.le
    · exact Set.mem_uIcc_of_ge h₁.le h₂.le
  have hlev : level ε (Γ.abscissa ε c e, c + ε * Γ.abscissa ε c e) = c := by
    simp [level]
  have h1 := h.mem_segment hc
  have h2 := h.mem_segment he'
  rw [← heq] at h2
  have hend := (Γ.meet e e' hne ⟨h1, h2⟩).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hend
  rcases mem_crossing.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hend with hz | hz <;>
    rw [hz] at hlev <;> linarith

/-- If two segments meet at no height between two given ones, their order is the same at both. -/
theorem abscissa_lt_of_lt {c d : ℝ} {e e' : Fin Γ.numEdges}
    (hne : ∀ t ∈ Set.uIcc c d, Γ.abscissa ε t e ≠ Γ.abscissa ε t e')
    (hd : Γ.abscissa ε d e < Γ.abscissa ε d e') : Γ.abscissa ε c e < Γ.abscissa ε c e' := by
  refine lt_of_le_of_ne (le_of_not_gt fun hc => ?_) (hne c Set.left_mem_uIcc)
  set u := Γ.abscissa ε c e - Γ.abscissa ε c e' with hu
  set v := Γ.abscissa ε d e' - Γ.abscissa ε d e with hv
  have huv : 0 < u + v := by linarith
  set s := u / (u + v) with hs
  have hs01 : 0 ≤ s ∧ s ≤ 1 :=
    ⟨div_nonneg (by linarith) huv.le, (div_le_one huv).2 (by linarith)⟩
  refine hne (c + s * (d - c)) ?_ ?_
  · rcases le_total c d with hcd | hcd
    · exact Set.mem_uIcc_of_le (by nlinarith) (by nlinarith)
    · exact Set.mem_uIcc_of_ge (by nlinarith) (by nlinarith)
  · have hkey : s * (u + v) = u := div_mul_cancel₀ _ huv.ne'
    have h1 := abscissa_eq_add (Γ := Γ) (ε := ε) c (c + s * (d - c)) e
    have h2 := abscissa_eq_add (Γ := Γ) (ε := ε) c (c + s * (d - c)) e'
    have h3 := abscissa_eq_add (Γ := Γ) (ε := ε) c d e
    have h4 := abscissa_eq_add (Γ := Γ) (ε := ε) c d e'
    rw [h1, h2]
    linear_combination (-(1 : ℝ)) * hkey - s * h3 + s * h4

/-- Between the heights `c` and `c'` lies the end point `p` only: then just below it pass the
segments that pass it and those from below, and just above it those that pass it and those that
go up from it. -/
theorem IsSweep.mem_crossing_iff (h : Γ.IsSweep ε) {p : ℝ × ℝ} {c c' : ℝ} (hp : p ∈ Γ.points)
    (hc : c < level ε p) (hc' : level ε p < c')
    (hsep : ∀ q ∈ Γ.points, q ≠ p → level ε q < c ∨ c' < level ε q) (e : Fin Γ.numEdges) :
    (e ∈ Γ.crossing ε c ↔ e ∈ Γ.crossing ε (level ε p) ∨ e ∈ Γ.lowerEnds ε p) ∧
      (e ∈ Γ.crossing ε c' ↔ e ∈ Γ.crossing ε (level ε p) ∨ e ∈ Γ.upperEnds ε p) ∧
      (e ∈ Γ.crossing ε (level ε p) → e ∉ Γ.lowerEnds ε p ∧ e ∉ Γ.upperEnds ε p) := by
  have key : ∀ q ∈ Γ.points, level ε q < c ∨ c' < level ε q ∨ q = p := fun q hq => by
    by_cases hqp : q = p
    · exact Or.inr (Or.inr hqp)
    · exact (hsep q hq hqp).imp_right Or.inl
  have hne := h.level_ne e
  have hlev : ∀ q ∈ Γ.points, level ε q = level ε p → q = p := fun q hq hql => h.injOn hq hp hql
  rcases key _ (tail_mem_points e) with ht | ht | ht <;>
    rcases key _ (head_mem_points e) with hh | hh | hh <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_crossing, mem_upperEnds, mem_lowerEnds] <;>
    grind

open Classical in
/-- The thicknesses that reach a point from below are, with their signs, those that go up. -/
theorem sum_signedThickness_lowerEnds (h : Γ.IsSweep ε) (p : ℝ × ℝ) :
    ∑ e ∈ Γ.lowerEnds ε p, Γ.signedThickness ε e =
      ∑ e ∈ Γ.upperEnds ε p, Γ.signedThickness ε e := by
  have hflow : (∑ e ∈ Finset.univ.filter (fun e => Γ.head e = p), (Γ.thickness e : ℤ)) =
      ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = p), (Γ.thickness e : ℤ) := by
    exact_mod_cast Γ.flow p
  rw [← sub_eq_zero] at hflow ⊢
  rw [← hflow]
  simp only [lowerEnds, upperEnds, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne := h.level_ne e
  have htne := Γ.tail_ne_head e
  simp only [signedThickness]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · by_cases ht : Γ.tail e = p
    · subst ht
      simp [hlt, hlt.not_gt, Ne.symm htne]
    · by_cases hh : Γ.head e = p
      · subst hh
        simp [hlt, hlt.not_gt, ht]
      · simp [ht, hh]
  · by_cases ht : Γ.tail e = p
    · subst ht
      simp [hlt, hlt.not_gt, Ne.symm htne]
    · by_cases hh : Γ.head e = p
      · subst hh
        simp [hlt, hlt.not_gt, ht]
      · simp [ht, hh]

end PlaneWeb

end GlFoam
