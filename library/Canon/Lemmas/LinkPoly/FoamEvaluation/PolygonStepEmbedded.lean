/-
Foams of polygon steps lie in the slab.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ConvexFan
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepIndex
import Canon.Lemmas.LinkPoly.FoamEvaluation.WallLevels

/-!
# Polygon steps in space

Walls of one web meet over common ends of its segments; the walls of the two webs and the membrane
meet in the middle plane, where they are segments that coincide or meet in common ends, and sides
and corners of the polygon.

* `GlFoam.IsPolygonStep.affineIndependent`, `GlFoam.IsPolygonStep.inter`: the triangulation of a
  polygon step is embedded.
* `GlFoam.polygon_mem_slab`, `GlFoam.polygon_lower_collar`, `GlFoam.polygon_upper_collar`: it is
  a product near the two planes of the slab, and lies between them.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

/-- The membrane is the lifted fan of the polygon. -/
theorem polygonVertex_membrane_lift (j : Fin n) :
    polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) = middleLift ∘ ![P j, P (j + 1), C] := by
  rw [polygonVertex_membrane]
  funext k
  fin_cases k <;> exact (middleLift_apply _).symm

namespace IsPolygonStep

variable (h : IsPolygonStep Γ Γ' m P C)
include h

/-- The triangles of a polygon step are not degenerate. -/
theorem affineIndependent (t : Fin (polygonSize Γ Γ' n)) :
    AffineIndependent ℝ (id ∘ polygonVertex Γ Γ' P C t) := by
  obtain ⟨σ, hσ⟩ := h.convex
  rw [Function.id_comp]
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonVertex_lower]
    exact wall_affineIndependent (Γ.tail_ne_head e).symm (by norm_num) j
  · rw [polygonVertex_upper]
    exact wall_affineIndependent (Γ'.tail_ne_head e) (by norm_num) j
  · rw [polygonVertex_membrane_lift]
    exact (hσ.fan_affineIndependent j).map' _ middleLift_injective

/-- A segment of the webs meets a triangle of the membrane in their common corners. -/
theorem segment_membrane_inter (x : Fin Γ.numEdges ⊕ Fin Γ'.numEdges) (j : Fin n) {a b : ℝ × ℝ}
    (hab : ({a, b} : Set (ℝ × ℝ)) = {unionTail Γ Γ' x, unionHead Γ Γ' x}) {q : ℝ × ℝ}
    (hq : q ∈ convexHull ℝ (Set.range ![P j, P (j + 1), C])) (hseg : q ∈ segment ℝ a b) :
    q ∈ convexHull ℝ (Set.range ![P j, P (j + 1), C] ∩ {a, b}) := by
  obtain ⟨σ, hσ⟩ := h.convex
  rcases h.polygon x with ⟨k, hk⟩ | hsub
  · have hk' : ({a, b} : Set (ℝ × ℝ)) = {P k, P (k + 1)} := hab.trans hk
    rw [hk']
    refine hσ.fan_side j k hq ?_
    rwa [← convexHull_pair, ← hk', convexHull_pair]
  · have hq' : q ∈ segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) := by
      rwa [← convexHull_pair, ← hab, convexHull_pair]
    have hfan : Set.range ![P j, P (j + 1), C] ⊆ convexHull ℝ (Set.range P) := by
      rw [range_triangle]
      rintro r (rfl | rfl | rfl)
      exacts [subset_convexHull ℝ _ ⟨j, rfl⟩, subset_convexHull ℝ _ ⟨j + 1, rfl⟩, hσ.centre_mem]
    obtain ⟨⟨k, rfl⟩, h2⟩ := hsub ⟨convexHull_min hfan (convex_convexHull ℝ _) hq, hq'⟩
    rw [← hab] at h2
    exact subset_convexHull ℝ _ ⟨hσ.fan_corner j k hq, h2⟩

/-- A wall of the lower web and one of the upper meet in their common part. -/
theorem lower_upper_inter (e : Fin Γ.numEdges) (e' : Fin Γ'.numEdges) (i j : Fin 4) :
    convexHull ℝ (Set.range (collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) i)) ∩
        convexHull ℝ (Set.range (collarFan (Γ'.tail e') (Γ'.head e') 1 (1 / 2) j)) ⊆
      convexHull ℝ (Set.range (collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) i) ∩
        Set.range (collarFan (Γ'.tail e') (Γ'.head e') 1 (1 / 2) j)) := by
  refine wall_opposite_inter (by norm_num) (by norm_num) ?_ i j
  rw [Set.pair_comm (Γ.head e), segment_symm ℝ (Γ.head e)]
  exact h.meet (Sum.inl e) (Sum.inr e')

/-- Two triangles of a polygon step meet only in what their common vertices span. -/
theorem inter (t t' : Fin (polygonSize Γ Γ' n)) :
    convexHull ℝ (Set.range (id ∘ polygonVertex Γ Γ' P C t)) ∩
        convexHull ℝ (Set.range (id ∘ polygonVertex Γ Γ' P C t')) ⊆
      convexHull ℝ (id '' (Set.range (polygonVertex Γ Γ' P C t) ∩
        Set.range (polygonVertex Γ Γ' P C t'))) := by
  obtain ⟨σ, hσ⟩ := h.convex
  simp only [Function.id_comp, Set.image_id]
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, i⟩, rfl⟩ | ⟨⟨e, i⟩, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases polygonTriangle_cases Γ Γ' t' with ⟨⟨e', j⟩, rfl⟩ | ⟨⟨e', j⟩, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [polygonVertex_lower, polygonVertex_upper, polygonVertex_membrane_lift,
      Set.range_comp]
  · rcases eq_or_ne e e' with rfl | hne
    · exact wall_inter (Γ.tail_ne_head e).symm (by norm_num) i j
    · refine wall_inter_of_meet (Γ.tail_ne_head e).symm (Γ.tail_ne_head e').symm ?_ i j
      rw [segment_symm ℝ (Γ.head e), segment_symm ℝ (Γ.head e'), Set.pair_comm (Γ.head e),
        Set.pair_comm (Γ.head e')]
      exact Γ.meet e e' hne
  · exact h.lower_upper_inter e e' i j
  · exact wall_middleLift_inter (by norm_num)
      (fun q => h.segment_membrane_inter (Sum.inl e) j (Set.pair_comm _ _)) i
  · rw [Set.inter_comm, Set.inter_comm (Set.range _)]
    exact h.lower_upper_inter e' e j i
  · rcases eq_or_ne e e' with rfl | hne
    · exact wall_inter (Γ'.tail_ne_head e) (by norm_num) i j
    · exact wall_inter_of_meet (Γ'.tail_ne_head e) (Γ'.tail_ne_head e') (Γ'.meet e e' hne) i j
  · exact wall_middleLift_inter (by norm_num)
      (fun q => h.segment_membrane_inter (Sum.inr e) j rfl) i
  · rw [Set.inter_comm, Set.inter_comm (middleLift '' _)]
    exact wall_middleLift_inter (by norm_num)
      (fun q => h.segment_membrane_inter (Sum.inl e') i (Set.pair_comm _ _)) j
  · rw [Set.inter_comm, Set.inter_comm (middleLift '' _)]
    exact wall_middleLift_inter (by norm_num)
      (fun q => h.segment_membrane_inter (Sum.inr e') i rfl) j
  · rw [← AffineMap.image_convexHull, ← AffineMap.image_convexHull,
      ← Set.image_inter middleLift_injective, ← Set.image_inter middleLift_injective,
      ← AffineMap.image_convexHull]
    exact Set.image_mono (hσ.fan_inter i j)

end IsPolygonStep

/-- The vertices are at their own places. -/
theorem polygon_injOn :
    Set.InjOn id (points (polygonVertex Γ Γ' P C) : Set ((ℝ × ℝ) × ℝ)) :=
  Function.injective_id.injOn

/-- The heights of the vertices of a polygon step. -/
theorem polygonVertex_height (t : Fin (polygonSize Γ Γ' n)) (k : Fin 3) :
    (∃ x, t = polygonLower Γ Γ' n x ∧
        (polygonVertex Γ Γ' P C t k).2 ∈ Set.Icc (0 : ℝ) (1 / 2)) ∨
      (∃ x, t = polygonUpper Γ Γ' n x ∧
        (polygonVertex Γ Γ' P C t k).2 ∈ Set.Icc (1 / 2 : ℝ) 1) ∨
      (polygonVertex Γ Γ' P C t k).2 = 1 / 2 := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · refine Or.inl ⟨_, rfl, ?_⟩
    rw [polygonVertex_lower, ← segment_eq_Icc (by norm_num)]
    exact collarFan_height_mem j k
  · refine Or.inr (Or.inl ⟨_, rfl, ?_⟩)
    rw [polygonVertex_upper, ← segment_eq_Icc (by norm_num), segment_symm]
    exact collarFan_height_mem j k
  · exact Or.inr (Or.inr (by
      rw [polygonVertex_membrane_lift, Function.comp_apply, middleLift_apply]))

/-- The foam of a polygon step lies in the slab. -/
theorem polygon_mem_slab :
    ∀ v ∈ points (polygonVertex Γ Γ' P C), v.2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  rcases polygonVertex_height (P := P) (C := C) t k with ⟨-, -, hh⟩ | ⟨-, -, hh⟩ | hh
  · exact ⟨hh.1, hh.2.trans (by norm_num)⟩
  · exact ⟨le_trans (by norm_num) hh.1, hh.2⟩
  · rw [hh]; norm_num

/-- Near the lower plane a polygon step is the product of the lower web with an interval. -/
theorem polygon_lower_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    ∃ fan : Fin Γ.numEdges × Fin 4 → Fin (polygonSize Γ Γ' n),
      (∀ e j, polygonLabel Γ Γ' n m (fan (e, j)) = Γ.thickness e ∧
        ∃ r, ∀ k, polygonVertex Γ Γ' P C (fan (e, j)) (k + r) =
          collarFan (Γ.head e) (Γ.tail e) 0 ε j k) ∧
      ∀ t k, (polygonVertex Γ Γ' P C t k).2 = 0 → t ∈ Set.range fan := by
  refine ⟨1 / 2, by norm_num, polygonLower Γ Γ' n, fun e j => ⟨?_, 0, fun k => by
      rw [add_zero, polygonVertex_lower]⟩, fun t k hk => ?_⟩
  · simp only [polygonLabel, polygonLower, Fin.append_left, Equiv.symm_apply_apply]
  rcases polygonVertex_height (P := P) (C := C) t k with ⟨x, rfl, -⟩ | ⟨-, -, hh⟩ | hh
  · exact ⟨x, rfl⟩
  · exact absurd hh.1 (by rw [hk]; norm_num)
  · rw [hk] at hh; norm_num at hh

/-- Near the upper plane a polygon step is the product of the upper web with an interval. -/
theorem polygon_upper_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    ∃ fan : Fin Γ'.numEdges × Fin 4 → Fin (polygonSize Γ Γ' n),
      (∀ e j, polygonLabel Γ Γ' n m (fan (e, j)) = Γ'.thickness e ∧
        ∃ r, ∀ k, polygonVertex Γ Γ' P C (fan (e, j)) (k + r) =
          collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε) j k) ∧
      ∀ t k, (polygonVertex Γ Γ' P C t k).2 = 1 → t ∈ Set.range fan := by
  refine ⟨1 / 2, by norm_num, polygonUpper Γ Γ' n, fun e j => ⟨?_, 0, fun k => by
      rw [add_zero, polygonVertex_upper, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]⟩,
    fun t k hk => ?_⟩
  · simp only [polygonLabel, polygonUpper, Fin.append_left, Fin.append_right,
      Equiv.symm_apply_apply]
  rcases polygonVertex_height (P := P) (C := C) t k with ⟨-, -, hh⟩ | ⟨x, rfl, -⟩ | hh
  · exact absurd hh.2 (by rw [hk]; norm_num)
  · exact ⟨x, rfl⟩
  · rw [hk] at hh; norm_num at hh

end GlFoam
