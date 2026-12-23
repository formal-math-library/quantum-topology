/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.MiddleSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Neighbours

/-!
# The objects next to the strands of a graph

The triangles of the sheets of a ribbon graph meet across the gaps of the coupons and in the middles
of the arcs.  So labels of the points of the sheets give objects that agree there.

## Main results

* `FurtherTheory.GraphHQFT.isMatched`: they agree along the bases of the coupons.
* `FurtherTheory.GraphHQFT.Dress.isJoined`: they agree in the middles of the arcs.
-/

open Set RibbonGraphB CategoryTheory
open FieldTheoryResults.CutOpen (edge_mem)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)

universe v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

namespace RibbonGraph.StripMap

variable (A : Γ.StripMap) (ρ : Γ.Flank → Bool)

/-- The side of a triangle in the middle of a coupon. -/
theorem face_near (a : Γ.Flank) :
    A.face ρ (a, true) (sideMiddlePoint 1) = sheet a (A.map a.1 (1, 0)) := by
  refine congrArg (fun p => sheet a (A.map a.1 p)) ?_
  cases ρ a <;> ext <;>
    simp [Fin.sum_univ_three, corner, cornerBit, level, outward]
  all_goals norm_num

/-- The side of a triangle in the middle of an arc. -/
theorem face_far (a : Γ.Flank) : A.face ρ (a, false) (sideMiddlePoint (bif ρ a then 0 else 2)) =
    sheet a (A.map a.1 (0, 0)) := by
  refine congrArg (fun p => sheet a (A.map a.1 p)) ?_
  cases ρ a <;> ext <;>
    simp [Fin.sum_univ_three, corner, cornerBit, level, outward]

/-- The middle of an end of a strip goes to a point of this end. -/
theorem exists_map_level (h : Fin Γ.arcs × Bool) (e : Bool) :
    ∃ ζ ∈ Icc (-1 : ℝ) 1, A.map h (level e, 0) = (level e, ζ) := by
  have h₀ : ((level e, 0) : ℝ × ℝ) ∈ stripBox := ⟨level_mem e, by norm_num⟩
  exact ⟨_, ((A.bijOn h).mapsTo h₀).2, Prod.ext
    ((sides_of_corners (A.continuousOn h) (A.bijOn h) (A.map_corner h)).2 e 0 (by norm_num)) rfl⟩

/-- Sheets that meet in the middles of arcs or coupons do so for all coordinates of the strips. -/
theorem sheet_map_eq {a b : Γ.Flank} {e : Bool}
    (h : ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, block a (level e, u) = block b (level e, u)) :
    sheet a (A.map a.1 (level e, 0)) = sheet b (A.map b.1 (level e, 0)) := by
  obtain ⟨ζ, hζ, h₁⟩ := A.exists_map_level a.1 e
  obtain ⟨ζ', hζ', h₂⟩ := A.exists_map_level b.1 e
  have h₀ : ((level e, 0) : ℝ × ℝ) ∈ stripBox := ⟨level_mem e, by norm_num⟩
  have h₃ := A.block_eq a b _ h₀ _ h₀ (h (0, 0) (by norm_num))
  rw [h₁, h₂] at h₃ ⊢
  have h₄ := (block_eq_block (mem_box_of_mem_stripBox (p := (level e, ζ)) ⟨level_mem e, hζ⟩)
    (mem_box_of_mem_stripBox (p := (level e, ζ')) ⟨level_mem e, hζ'⟩) h₃).1
  obtain rfl : ζ = ζ' := congrArg Prod.snd h₄
  exact h _ (edge_mem hζ)

/-- Triangles meet across the gaps of a coupon. -/
theorem face_next (a : Γ.Leg × Bool) :
    A.face ρ (((Leg.next a).1.tip, (Leg.next a).2), true) (sideMiddlePoint 1) =
      A.face ρ ((a.1.tip, a.2), true) (sideMiddlePoint 1) := by
  rw [face_near, face_near]
  exact A.sheet_map_eq (e := true) fun u hu => block_one_next a hu

/-- Triangles meet in the middle of an arc. -/
theorem face_not (a : Γ.Flank) :
    A.face ρ (((a.1.1, !a.1.2), !a.2), false)
        (sideMiddlePoint (bif ρ ((a.1.1, !a.1.2), !a.2) then 0 else 2)) =
      A.face ρ (a, false) (sideMiddlePoint (bif ρ a then 0 else 2)) := by
  rw [face_far, face_far]
  exact A.sheet_map_eq (e := false) fun u _ => block_zero_not a u

end RibbonGraph.StripMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Λ : Type*} (f : Λ → C) (χ : W.W → Λ)
  (A : Γ.StripMap) (ρ : Γ.Flank → Bool)

/-- **The objects next to the strands** at a coupon agree along its bases, for labels on the
sheets. -/
theorem isMatched : IsMatched fun (l : Γ.Leg) near o i =>
    f (χ (A.face ρ ((l.tip, !o), near) (sideMiddlePoint i))) where
  bottom c i := by
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => exact dif_pos hi
    | succ i =>
      have h := A.face_next ρ (⟨c, false, i, by omega⟩, true)
      have hn : RibbonGraph.Leg.next (Γ := Γ) (⟨c, false, i, by omega⟩, true) =
          (⟨c, false, i + 1, hi⟩, false) := by
        simp [RibbonGraph.Leg.next, nextSide, hi]
      rw [hn] at h
      exact congrArg (fun w => f (χ w)) h.symm
  top c i := by
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero =>
      by_cases h₀ : 0 < (Γ.legs c false).length
      · have h := A.face_next ρ (⟨c, false, 0, h₀⟩, false)
        have hn : RibbonGraph.Leg.next (Γ := Γ) (⟨c, false, 0, h₀⟩, false) =
            (⟨c, true, 0, hi⟩, true) := by
          simp [RibbonGraph.Leg.next, nextSide, hi]
        rw [hn] at h
        exact (dif_pos h₀).trans (congrArg (fun w => f (χ w)) h.symm)
      · exact (dif_neg h₀).trans (dif_pos hi)
    | succ i =>
      have h := A.face_next ρ (⟨c, true, i, by omega⟩, false)
      have hn : RibbonGraph.Leg.next (Γ := Γ) (⟨c, true, i, by omega⟩, false) =
          (⟨c, true, i + 1, hi⟩, true) := by
        simp [RibbonGraph.Leg.next, nextSide, hi]
      rw [hn] at h
      exact congrArg (fun w => f (χ w)) h.symm

omit [Category.{v} C] [MonoidalCategory C] in
/-- **The objects on both sides of the arcs** agree in their middles, for labels on the sheets. -/
theorem Dress.isJoined {ι : Type} (tip : ι → Fin Γ.arcs × Bool) : IsJoined tip ρ
    (fun h near o i => f (χ (A.face ρ ((endOf tip h, !o), near) (sideMiddlePoint i))))
    (fun r => f (χ (A.face ρ (((r, true), false), false)
      (sideMiddlePoint (bif ρ ((r, true), false) then 0 else 2)))))
    fun r => f (χ (A.face ρ (((r, true), true), false)
      (sideMiddlePoint (bif ρ ((r, true), true) then 0 else 2)))) := by
  have key : ∀ (h : Fin Γ.arcs × Bool) o, f (χ (A.face ρ ((h, o), false)
      (sideMiddlePoint (bif ρ (h, o) then 0 else 2)))) = bif h.2 then f (χ (A.face ρ
        (((h.1, true), o), false) (sideMiddlePoint (bif ρ ((h.1, true), o) then 0 else 2))))
      else f (χ (A.face ρ (((h.1, true), !o), false)
        (sideMiddlePoint (bif ρ ((h.1, true), !o) then 0 else 2)))) := by
    rintro ⟨r, e⟩ o
    cases e
    · exact congrArg (fun w => f (χ w)) (A.face_not ρ ((r, false), o)).symm
    · rfl
  exact ⟨fun h => key _ false, fun h => key _ true⟩

end FurtherTheory.GraphHQFT

end
