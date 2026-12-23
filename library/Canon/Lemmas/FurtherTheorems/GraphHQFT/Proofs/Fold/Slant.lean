/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Lines across a tetrahedron

The lines of a direction that is parallel to no side enter a tetrahedron through some of its faces
and leave it through the others.

## Main definitions

* `FurtherTheorems.GraphHQFT.Slant`: a direction.
* `FurtherTheorems.GraphHQFT.Slant.height`: the distance to the faces behind a point.
* `FurtherTheorems.GraphHQFT.Slant.length`: the length of the segment through a point.
* `FurtherTheorems.GraphHQFT.Slant.slide`: a point of this segment, by its height.
-/

open Set

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **A direction across a tetrahedron** that is parallel to no side. -/
structure Slant where
  /-- The coordinates. -/
  coord : Fin 4 → ℝ
  coord_ne : ∀ i, coord i ≠ 0
  sum_coord : ∑ i, coord i = 0

namespace Slant

variable (w : Slant)

/-- The opposite direction. -/
def neg : Slant where
  coord i := -w.coord i
  coord_ne i := neg_ne_zero.2 (w.coord_ne i)
  sum_coord := by rw [Finset.sum_neg_distrib, w.sum_coord, neg_zero]

theorem exists_coord_pos : ∃ i, 0 < w.coord i := by
  by_contra! h
  exact w.coord_ne 0 ((Finset.sum_eq_zero_iff_of_nonpos fun i _ => h i).1 w.sum_coord 0
    (Finset.mem_univ 0))

/-- The corners ahead. -/
def ahead : Finset (Fin 4) :=
  {i | 0 < w.coord i}

theorem mem_ahead {i : Fin 4} : i ∈ w.ahead ↔ 0 < w.coord i := by
  simp [ahead]

theorem nonempty_ahead : w.ahead.Nonempty :=
  w.exists_coord_pos.imp fun _ => w.mem_ahead.2

/-- **The distance to the faces behind a point.** -/
def height (y : stdSimplex ℝ (Fin 4)) : ℝ :=
  w.ahead.inf' w.nonempty_ahead fun i => y i / w.coord i

theorem continuous_height : Continuous w.height :=
  Continuous.finset_inf'_apply _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).div_const _

variable {w} {y y' : stdSimplex ℝ (Fin 4)} {s : ℝ}

theorem height_mul_le {i : Fin 4} (hi : 0 < w.coord i) : w.height y * w.coord i ≤ y i :=
  (le_div_iff₀ hi).1 (Finset.inf'_le _ (w.mem_ahead.2 hi))

theorem exists_eq_height : ∃ i, 0 < w.coord i ∧ y i = w.height y * w.coord i := by
  obtain ⟨i, hi, h⟩ := w.ahead.exists_mem_eq_inf' w.nonempty_ahead fun i => y i / w.coord i
  have hi := w.mem_ahead.1 hi
  exact ⟨i, hi, ((eq_div_iff hi.ne').1 h).symm⟩

theorem height_nonneg : 0 ≤ w.height y := by
  obtain ⟨i, hi, h⟩ := exists_eq_height (w := w) (y := y)
  exact nonneg_of_mul_nonneg_left (h ▸ y.2.1 i) hi

theorem height_eq_zero_iff : w.height y = 0 ↔ ∃ i, 0 < w.coord i ∧ y i = 0 := by
  refine ⟨fun h => ?_, fun ⟨i, hi, h⟩ => le_antisymm ?_ height_nonneg⟩
  · obtain ⟨i, hi, e⟩ := exists_eq_height (w := w) (y := y)
    exact ⟨i, hi, by rw [e, h, zero_mul]⟩
  · exact nonpos_of_mul_nonpos_left ((height_mul_le hi).trans h.le) hi

/-- Along a line the height grows with the parameter. -/
theorem height_eq_add (h : ∀ i, y' i = y i + s * w.coord i) : w.height y' = w.height y + s := by
  obtain ⟨i, hi, e⟩ := exists_eq_height (w := w) (y := y)
  obtain ⟨i', hi', e'⟩ := exists_eq_height (w := w) (y := y')
  have h₁ := height_mul_le (y := y') hi
  have h₂ := height_mul_le (y := y) hi'
  rw [h, e] at h₁
  rw [h] at e'
  refine le_antisymm (le_of_mul_le_mul_right (by linarith) hi)
    (le_of_mul_le_mul_right (by linarith) hi')

variable (w) in
/-- **The length of the segment through a point.** -/
def length (y : stdSimplex ℝ (Fin 4)) : ℝ :=
  w.height y + w.neg.height y

theorem continuous_length : Continuous w.length :=
  w.continuous_height.add w.neg.continuous_height

theorem length_nonneg : 0 ≤ w.length y :=
  add_nonneg height_nonneg height_nonneg

theorem height_le_length : w.height y ≤ w.length y :=
  le_add_of_nonneg_right height_nonneg

theorem length_eq_height_iff : w.length y = w.height y ↔ ∃ i, w.coord i < 0 ∧ y i = 0 := by
  rw [length, add_eq_left, height_eq_zero_iff]
  exact exists_congr fun i => and_congr_left' neg_pos

theorem length_eq (h : ∀ i, y' i = y i + s * w.coord i) : w.length y' = w.length y := by
  have h' : ∀ i, y' i = y i + -s * w.neg.coord i := fun i => (h i).trans (by simp [neg])
  rw [length, height_eq_add h, height_eq_add h', length]
  ring

/-- **The point of given height** on the segment through a point. -/
def slide (w : Slant) (y : stdSimplex ℝ (Fin 4)) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ w.length y) :
    stdSimplex ℝ (Fin 4) :=
  ⟨fun i => y i + (t - w.height y) * w.coord i, fun i => by
    rcases (w.coord_ne i).lt_or_gt with hi | hi
    · have h := height_mul_le (w := w.neg) (y := y) (neg_pos.2 hi)
      have h' : (t - w.height y) * -w.coord i ≤ w.neg.height y * -w.coord i :=
        mul_le_mul_of_nonneg_right (by unfold length at h₁; linarith) (neg_pos.2 hi).le
      change _ * -w.coord i ≤ _ at h
      linarith
    · have h := height_mul_le (y := y) hi
      have h' := mul_nonneg h₀ hi.le
      linarith, by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, w.sum_coord, mul_zero, add_zero]
    exact y.2.2⟩

theorem slide_apply {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ w.length y) (i : Fin 4) :
    w.slide y t h₀ h₁ i = y i + (t - w.height y) * w.coord i :=
  rfl

theorem height_slide {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ w.length y) :
    w.height (w.slide y t h₀ h₁) = t := by
  rw [height_eq_add (slide_apply h₀ h₁)]
  ring

end Slant

end FurtherTheorems.GraphHQFT

end
