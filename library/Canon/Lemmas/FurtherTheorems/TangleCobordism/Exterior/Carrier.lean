/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Close

/-!
# The points of a closed tangle

A tangle `T` that is closed by the mirror image of `T₀` consists of the points of `T` in the box and
of points outside the box that do not depend on `T`.

## Main definitions

* `FurtherTheorems.TangleCobordism.exterior T₀`: the points outside the box.
* `FurtherTheorems.TangleCobordism.carrier_closeLink`: the points of the closed tangle.
-/

open Set
open scoped ContDiff Topology Manifold

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace)

variable {k l k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {a b : Fin k ≃ Fin k₀}

/-- The part outside the box of a tangle that is closed by the mirror image of `T₀`: the half-lines
up to the distance `1` from the box, and the mirror image with the lines that come back to them. -/
def exterior (T₀ : TangleB k₀ l₀) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ i, ∃ t ∈ ({0, 1} : Set ℝ), ∃ d ∈ Icc (0 : ℝ) 1, p = rayPoint (T₀.arc i t) d} ∪
    {p | ∃ x, ∃ u ∈ Ico (0 : ℝ) 1, p = outerSpace T₀.height (T₀.curve x (curvePar x u))}

/-- The mirror image of an arc starts on the half-line over the end of the arc. -/
theorem outerSpace_arc_backPar_zero (h₀ : HasRays T₀) (i : Fin k₀) :
    outerSpace T₀.height (T₀.arc i (backPar 0)) = rayPoint (T₀.arc i 1) 1 := by
  rw [backPar_of_le (by norm_num), show (4 : ℝ) - 3 * 0 = 1 + 3 by norm_num,
    h₀.stop i 3 (by norm_num), outerSpace_rayPoint T₀.height_pos (height_arc_one T₀ i)
      (by norm_num)]
  norm_num

/-- The points of a closed tangle. -/
theorem carrier_closeLink (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b) :
    (closeLink h₀ h he).carrier = toDiagramSpace '' (T.carrier ∪ exterior T₀) := by
  rw [closeLink, carrier_glueLink]
  apply subset_antisymm
  · refine iUnion_subset fun x => ?_
    rintro _ ⟨u, hu, rfl⟩
    refine mem_image_of_mem _ ?_
    rcases x with (i | j) | x
    · by_cases hs : 3 * u - 1 ∈ Icc (0 : ℝ) 1
      · exact Or.inl (TangleB.curve_mem_carrier T (Sum.inl i) fun _ _ => hs)
      · obtain ⟨t, ht, d, hd, e1, e2⟩ := h.exists_rayPoint i hs
        have hd1 : d ≤ 1 := by
          rcases ht with rfl | rfl <;> linarith [hu.1, hu.2]
        obtain ⟨i', hi'⟩ : ∃ i', T.arc i t = T₀.arc i' t := by
          rcases ht with rfl | rfl
          · exact ⟨a i, he.start i⟩
          · exact ⟨b i, he.stop i⟩
        exact Or.inr (Or.inl ⟨i', t, ht, d, ⟨hd.le, hd1⟩, e2.trans (by rw [hi'])⟩)
    · exact Or.inl (TangleB.curve_mem_carrier T (Sum.inr j) fun _ h => by simp at h)
    · exact Or.inr (Or.inr ⟨x, u, hu, boxPiece_inr T₀ T x u⟩)
  · rintro _ ⟨p, hp | hp | hp, rfl⟩
    · obtain ⟨x, u, hu, rfl⟩ := exists_boxPiece_inl T₀ hp
      exact mem_iUnion.2 ⟨Sum.inl x, u, hu, rfl⟩
    · obtain ⟨i, t, rfl | rfl, d, hd, rfl⟩ := hp
      · refine mem_iUnion.2 ⟨Sum.inl (Sum.inl (a.symm i)), (1 - d) / 3,
          ⟨by linarith [hd.2], by linarith [hd.1]⟩, congrArg toDiagramSpace ?_⟩
        show T.arc (a.symm i) (3 * ((1 - d) / 3) - 1) = _
        rw [show 3 * ((1 - d) / 3) - 1 = -d by ring, h.start _ d hd.1, he.start,
          Equiv.apply_symm_apply]
      · rcases hd.2.eq_or_lt with rfl | hd1
        · exact mem_iUnion.2 ⟨Sum.inr (Sum.inl i), 0, ⟨le_rfl, one_pos⟩,
            congrArg toDiagramSpace (outerSpace_arc_backPar_zero h₀ i)⟩
        · refine mem_iUnion.2 ⟨Sum.inl (Sum.inl (b.symm i)), (2 + d) / 3,
            ⟨by linarith [hd.1], by linarith⟩, congrArg toDiagramSpace ?_⟩
          show T.arc (b.symm i) (3 * ((2 + d) / 3) - 1) = _
          rw [show 3 * ((2 + d) / 3) - 1 = 1 + d by ring, h.stop _ d hd.1, he.stop,
            Equiv.apply_symm_apply]
    · obtain ⟨x, u, hu, rfl⟩ := hp
      exact mem_iUnion.2 ⟨Sum.inr x, u, hu, congrArg toDiagramSpace (boxPiece_inr T₀ T x u)⟩

/-- The exterior does not meet the open box. -/
theorem exterior_notMem (h₀ : HasRays T₀) {p : ℝ × ℝ × ℝ} (hp : p ∈ exterior T₀) (hx : 0 ≤ p.1) :
    p.2.2 ≤ 0 ∨ T₀.height ≤ p.2.2 := by
  have hr : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∀ d ≥ 0, (rayPoint (T₀.arc i t) d).2.2 ≤ 0 ∨
      T₀.height ≤ (rayPoint (T₀.arc i t) d).2.2 := fun i t ht d hd => by
    rcases rayPoint_height T₀.height_pos (height_of_mem T₀ i ht) d with h1 | h1 <;> rw [h1]
    · exact Or.inl (neg_nonpos.2 hd)
    · exact Or.inr (le_add_of_nonneg_right hd)
  rcases hp with ⟨i, t, ht, d, hd, rfl⟩ | ⟨x, u, hu, rfl⟩
  · exact hr i t ht d hd.1
  · by_cases h1 : (∃ j, x = Sum.inr j) ∨ 0 < u
    · rw [← boxPiece_inr T₀ T₀] at hx ⊢
      rcases boxPiece_inr_notMem (T := T₀) h₀ x hu h1 hx with h2 | h2
      · exact Or.inl (h2.le.trans (by norm_num))
      · exact Or.inr (by linarith)
    · obtain ⟨h2, h3⟩ := not_or.1 h1
      obtain rfl : u = 0 := le_antisymm (not_lt.1 h3) hu.1
      rcases x with i | j
      · have h4 := hr i 1 (by simp) 1 one_pos.le
        rwa [← outerSpace_arc_backPar_zero h₀] at h4
      · exact absurd ⟨j, rfl⟩ h2

end FurtherTheorems.TangleCobordism
