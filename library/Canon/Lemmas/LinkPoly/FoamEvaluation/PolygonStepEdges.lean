/-
The edges of a polygon step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FanTriangulation
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepIndex
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded

/-!
# The edges of a polygon step

The triangles of a polygon step make up fans.  The bottom and the top edges have one side, an
upright edge carries the walls of the segments at its point, and an edge of the middle plane
carries a lower wall, an upper wall and the membrane, as many as the step of the flow prescribes:
their thicknesses balance when they are counted by their directions.

* `GlFoam.IsFlowStep.edgeShape`: every edge is that of a foam.
* `GlFoam.IsFlowStep.isRightHanded`: the laws at bindings and the right-hand rule.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

omit [NeZero n] in
/-- The thickness of a triangle below. -/
theorem polygonLabel_lower (e : Fin Γ.numEdges) (j : Fin 4) :
    polygonLabel Γ Γ' n m (polygonLower Γ Γ' n (e, j)) = Γ.thickness e := by
  simp only [polygonLabel, polygonLower, Fin.append_left, Equiv.symm_apply_apply]

omit [NeZero n] in
/-- The thickness of a triangle above. -/
theorem polygonLabel_upper (e : Fin Γ'.numEdges) (j : Fin 4) :
    polygonLabel Γ Γ' n m (polygonUpper Γ Γ' n (e, j)) = Γ'.thickness e := by
  simp only [polygonLabel, polygonUpper, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply]

omit [NeZero n] in
/-- The thickness of a triangle of the membrane. -/
theorem polygonLabel_membrane (j : Fin n) :
    polygonLabel Γ Γ' n m (polygonMembrane Γ Γ' j) = m := by
  simp only [polygonLabel, polygonMembrane, Fin.append_right]

/-- The vertices of a triangle below: two corners of its rectangle and its centre. -/
theorem polygonLower_vertices (e : Fin Γ.numEdges) (j : Fin 4) :
    let R : Fin 4 → (ℝ × ℝ) × ℝ :=
      ![(Γ.head e, 0), (Γ.tail e, 0), (Γ.tail e, 1 / 2), (Γ.head e, 1 / 2)]
    polygonVertex Γ Γ' P C (polygonLower Γ Γ' n (e, j)) 0 = R j ∧
      polygonVertex Γ Γ' P C (polygonLower Γ Γ' n (e, j)) 1 = R (j + 1) ∧
      polygonVertex Γ Γ' P C (polygonLower Γ Γ' n (e, j)) 2 =
        ((1 / 2 : ℝ) • (Γ.head e + Γ.tail e), (0 + 1 / 2) / 2) := by
  rw [polygonVertex_lower]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- The vertices of a triangle above: two corners of its rectangle and its centre. -/
theorem polygonUpper_vertices (e : Fin Γ'.numEdges) (j : Fin 4) :
    let R : Fin 4 → (ℝ × ℝ) × ℝ :=
      ![(Γ'.tail e, 1), (Γ'.head e, 1), (Γ'.head e, 1 / 2), (Γ'.tail e, 1 / 2)]
    polygonVertex Γ Γ' P C (polygonUpper Γ Γ' n (e, j)) 0 = R j ∧
      polygonVertex Γ Γ' P C (polygonUpper Γ Γ' n (e, j)) 1 = R (j + 1) ∧
      polygonVertex Γ Γ' P C (polygonUpper Γ Γ' n (e, j)) 2 =
        ((1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e), (1 + 1 / 2) / 2) := by
  rw [polygonVertex_upper]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- The vertices of a triangle of the membrane. -/
theorem polygonMembrane_vertices (j : Fin n) :
    polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) 0 = (P j, 1 / 2) ∧
      polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) 1 = (P (j + 1), 1 / 2) ∧
      polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) 2 = (C, 1 / 2) := by
  rw [polygonVertex_membrane]
  exact ⟨rfl, rfl, rfl⟩

omit [NeZero n] in
/-- Different places in the fans are different triangles. -/
theorem polygonTriangle_inj :
    Function.Injective (Sum.elim (polygonLower Γ Γ' n)
      (Sum.elim (polygonUpper Γ Γ' n) (polygonMembrane Γ Γ'))) := by
  rintro (⟨a, x⟩ | ⟨a, x⟩ | x) (⟨b, y⟩ | ⟨b, y⟩ | y) h <;>
    have hv := congrArg Fin.val h <;>
    simp only [polygonLower, polygonUpper, polygonMembrane, Sum.elim_inl, Sum.elim_inr,
      Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, Prod.mk.injEq] at hv ⊢
  all_goals omega

/-- The four corners of a fan of a wall. -/
theorem fin4_eq (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

/-- The corners of a wall below differ. -/
theorem lowerRim_injective {a b : ℝ × ℝ} (hab : a ≠ b) :
    Function.Injective ![(b, (0 : ℝ)), (a, 0), (a, 1 / 2), (b, 1 / 2)] := by
  intro x y
  rcases fin4_eq x with rfl | rfl | rfl | rfl <;> rcases fin4_eq y with rfl | rfl | rfl | rfl <;>
    simp [hab, hab.symm]

/-- The corners of a wall above differ. -/
theorem upperRim_injective {a b : ℝ × ℝ} (hab : a ≠ b) :
    Function.Injective ![(a, (1 : ℝ)), (b, 1), (b, 1 / 2), (a, 1 / 2)] := by
  intro x y
  rcases fin4_eq x with rfl | rfl | rfl | rfl <;> rcases fin4_eq y with rfl | rfl | rfl | rfl <;>
    simp [hab, hab.symm]

/-- Triangles with one centre lie in one fan. -/
theorem polygon_fan_cases {t t' : Fin (polygonSize Γ Γ' n)}
    (ha : polygonVertex Γ Γ' P C t 2 = polygonVertex Γ Γ' P C t' 2) :
    (∃ a x y, t = polygonLower Γ Γ' n (a, x) ∧ t' = polygonLower Γ Γ' n (a, y)) ∨
      (∃ a x y, t = polygonUpper Γ Γ' n (a, x) ∧ t' = polygonUpper Γ Γ' n (a, y)) ∨
      ∃ x y, t = polygonMembrane Γ Γ' x ∧ t' = polygonMembrane Γ Γ' y := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨a, x⟩, rfl⟩ | ⟨⟨a, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases polygonTriangle_cases Γ Γ' t' with ⟨⟨b, y⟩, rfl⟩ | ⟨⟨b, y⟩, rfl⟩ | ⟨y, rfl⟩ <;>
    have h₁ := congrArg Prod.fst ha <;> have h₂ := congrArg Prod.snd ha <;>
    simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at h₁ h₂ <;>
    (try norm_num at h₂)
  · rw [add_comm (Γ.head a), add_comm (Γ.head b)] at h₁
    obtain rfl := middle_inj Γ h₁
    exact Or.inl ⟨a, x, y, rfl, rfl⟩
  · obtain rfl := middle_inj Γ' h₁
    exact Or.inr (Or.inl ⟨a, x, y, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨x, y, rfl, rfl⟩)

namespace IsFlowStep

variable (h : IsFlowStep Γ Γ' m P C)

include h

/-- The labels are positive. -/
theorem label_pos (t : Fin (polygonSize Γ Γ' n)) : 0 < polygonLabel Γ Γ' n m t := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonLabel_lower]; exact Γ.thickness_pos e
  · rw [polygonLabel_upper]; exact Γ'.thickness_pos e
  · rw [polygonLabel_membrane]; exact h.pos

/-- The triangles of a step are those of fans with closed rims. -/
theorem isFanTriangulation :
    IsFanTriangulation (polygonVertex Γ Γ' P C) (polygonLabel Γ Γ' n m) := by
  have hcc : ∀ k, C ≠ P k := h.centre_ne_corner
  have hce := h.centre_ne_end
  refine ⟨fun t t' e => ?_, fun {t t'} ha e => ?_, fun {t t'} ha e => ?_, fun {t t'} ha e e' => ?_,
    fun t => ?_⟩
  · have fin4 : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
    have level : ∀ {u u' : (ℝ × ℝ) × ℝ}, u = u' → u.1 = u'.1 ∧ u.2 = u'.2 := fun e => by
      rw [e]; exact ⟨rfl, rfl⟩
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨a, x⟩, rfl⟩ | ⟨⟨a, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases polygonTriangle_cases Γ Γ' t' with ⟨⟨b, y⟩, rfl⟩ | ⟨⟨b, y⟩, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at e <;>
      (try rcases fin4 y with rfl | rfl | rfl | rfl) <;>
      (try simp only [Matrix.cons_val] at e) <;> obtain ⟨e₁, e₂⟩ := level e <;>
      norm_num at e₂
    all_goals first
      | exact hcc _ e₁
      | exact (hce (Sum.inl b)).1 e₁
      | exact (hce (Sum.inl b)).2 e₁
      | exact (hce (Sum.inr b)).1 e₁
      | exact (hce (Sum.inr b)).2 e₁
  · rcases polygon_fan_cases ha with ⟨a, x, y, rfl, rfl⟩ | ⟨a, x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
    · rw [(polygonLower_vertices _ x).1, (polygonLower_vertices _ y).1] at e
      rw [lowerRim_injective (Γ.tail_ne_head a) e]
    · rw [(polygonUpper_vertices _ x).1, (polygonUpper_vertices _ y).1] at e
      rw [upperRim_injective (Γ'.tail_ne_head a) e]
    · rw [(polygonMembrane_vertices x).1, (polygonMembrane_vertices y).1] at e
      rw [h.injective (congrArg Prod.fst e)]
  · rcases polygon_fan_cases ha with ⟨a, x, y, rfl, rfl⟩ | ⟨a, x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
    · rw [(polygonLower_vertices _ x).2.1, (polygonLower_vertices _ y).2.1] at e
      rw [add_right_cancel (lowerRim_injective (Γ.tail_ne_head a) e)]
    · rw [(polygonUpper_vertices _ x).2.1, (polygonUpper_vertices _ y).2.1] at e
      rw [add_right_cancel (upperRim_injective (Γ'.tail_ne_head a) e)]
    · rw [(polygonMembrane_vertices x).2.1, (polygonMembrane_vertices y).2.1] at e
      rw [add_right_cancel (h.injective (congrArg Prod.fst e))]
  · rcases polygon_fan_cases ha with ⟨a, x, y, rfl, rfl⟩ | ⟨a, x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
    · rw [(polygonLower_vertices _ y).1, (polygonLower_vertices _ x).2.1] at e
      rw [(polygonLower_vertices _ y).2.1, (polygonLower_vertices _ x).1] at e'
      obtain rfl := lowerRim_injective (Γ.tail_ne_head a) e
      have := lowerRim_injective (Γ.tail_ne_head a) e'
      exact (by decide : ∀ z : Fin 4, z + 1 + 1 ≠ z) x this
    · rw [(polygonUpper_vertices _ y).1, (polygonUpper_vertices _ x).2.1] at e
      rw [(polygonUpper_vertices _ y).2.1, (polygonUpper_vertices _ x).1] at e'
      obtain rfl := upperRim_injective (Γ'.tail_ne_head a) e
      have := upperRim_injective (Γ'.tail_ne_head a) e'
      exact (by decide : ∀ z : Fin 4, z + 1 + 1 ≠ z) x this
    · rw [(polygonMembrane_vertices y).1, (polygonMembrane_vertices x).2.1] at e
      rw [(polygonMembrane_vertices y).2.1, (polygonMembrane_vertices x).1] at e'
      obtain rfl := h.injective (congrArg Prod.fst e)
      refine (h.succ_ne (x + 1)).2 ?_
      rw [add_sub_cancel_right]
      exact congrArg Prod.fst e'
  · rcases polygonTriangle_cases Γ Γ' t with ⟨⟨a, x⟩, rfl⟩ | ⟨⟨a, x⟩, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨polygonLower Γ Γ' n (a, x + 1), by simp only [polygonLower_vertices],
        by simp only [polygonLower_vertices], by simp only [polygonLabel_lower]⟩
    · exact ⟨polygonUpper Γ Γ' n (a, x + 1), by simp only [polygonUpper_vertices],
        by simp only [polygonUpper_vertices], by simp only [polygonLabel_upper]⟩
    · exact ⟨polygonMembrane Γ Γ' (x + 1), by simp only [polygonMembrane_vertices],
        by simp only [polygonMembrane_vertices], by simp only [polygonLabel_membrane]⟩

/-- The vertices of a triangle differ. -/
theorem vertex_injective (t : Fin (polygonSize Γ Γ' n)) :
    Function.Injective (polygonVertex Γ Γ' P C t) :=
  h.isFanTriangulation.vertex_injective t

/-- A triangle is fixed by its vertices. -/
theorem triangle_injective :
    Function.Injective fun t => Finset.univ.image (polygonVertex Γ Γ' P C t) :=
  h.isFanTriangulation.triangle_injective

/-- A bottom edge has one side. -/
theorem edgeShape_bottom (e : Fin Γ.numEdges) :
    EdgeShape (polygonVertex Γ Γ' P C) (polygonLabel Γ Γ' n m) (polygonLower Γ Γ' n (e, 0), 0) := by
  refine Or.inl ⟨Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2
    ⟨self_mem_sidesAlong _, fun x hx => ?_⟩⟩, Or.inl ?_⟩
  · obtain ⟨hk, he⟩ := (h.isFanTriangulation.mem_sidesAlong_rim _ x).1 hx
    obtain ⟨t, k⟩ := x
    simp only at hk
    subst hk
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨a, x⟩, rfl⟩ | ⟨⟨a, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
      simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at he <;>
      (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
      simp at he
    obtain rfl : a = e := Γ.eq_of_ends (by rw [Sym2.eq_iff]; tauto)
    rfl
  · simp [tail, head, polygonLower_vertices]

/-- A top edge has one side. -/
theorem edgeShape_top (e : Fin Γ'.numEdges) :
    EdgeShape (polygonVertex Γ Γ' P C) (polygonLabel Γ Γ' n m) (polygonUpper Γ Γ' n (e, 0), 0) := by
  refine Or.inl ⟨Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2
    ⟨self_mem_sidesAlong _, fun x hx => ?_⟩⟩, Or.inr ?_⟩
  · obtain ⟨hk, he⟩ := (h.isFanTriangulation.mem_sidesAlong_rim _ x).1 hx
    obtain ⟨t, k⟩ := x
    simp only at hk
    subst hk
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨a, x⟩, rfl⟩ | ⟨⟨a, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
      simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at he <;>
      (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
      simp at he
    obtain rfl : a = e := Γ'.eq_of_ends (by rw [Sym2.eq_iff]; tauto)
    rfl
  · simp [tail, head, polygonUpper_vertices]

open Classical in
/-- An upright edge over a point of the first web carries the walls there. -/
theorem edgeShape_lowerUpright (e : Fin Γ.numEdges) (j : Fin 4) (hj : j = 1 ∨ j = 3) :
    EdgeShape (polygonVertex Γ Γ' P C) (polygonLabel Γ Γ' n m)
      (polygonLower Γ Γ' n (e, j), 0) := by
  set p := if j = 1 then Γ.tail e else Γ.head e with hp
  set side : Fin Γ.numEdges → Fin (polygonSize Γ Γ' n) × Fin 3 := fun a =>
    (polygonLower Γ Γ' n (a, if Γ.tail a = p then 1 else 3), 0) with hside
  have he : side e = (polygonLower Γ Γ' n (e, j), 0) := by
    rcases hj with rfl | rfl <;> simp [hside, hp, Γ.tail_ne_head e]
  have hedge : ∀ a ∈ Γ.segmentsThrough p,
      s(tail (polygonVertex Γ Γ' P C) (side a), head (polygonVertex Γ Γ' P C) (side a)) =
        s((p, (0 : ℝ)), (p, 1 / 2)) := fun a ha => by
    by_cases ht : Γ.tail a = p
    · simp [hside, tail, head, polygonLower_vertices, ht]
    · simp [hside, tail, head, polygonLower_vertices, ht,
        (PlaneWeb.mem_segmentsThrough.1 ha).resolve_left ht]
  rw [← he]
  have hm : e ∈ Γ.segmentsThrough p := by
    refine PlaneWeb.mem_segmentsThrough.2 ?_
    rw [hp]
    split_ifs <;> simp
  refine edgeShape_vertical Γ (z₀ := 0) (z₁ := 1 / 2) (zc := (0 + 1 / 2) / 2) (by norm_num) side
    (fun a b hab => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => ?_) (fun a _ => ?_)
    (fun a ha => ?_) hm
  · have := @polygonTriangle_inj n Γ Γ' (Sum.inl (a, _)) (Sum.inl (b, _)) (congrArg Prod.fst hab)
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    exact this.1
  · simp [hside, tail, head, polygonLower_vertices, ha]
  · have : Γ.tail a ≠ p := fun e => Γ.tail_ne_head a (e.trans ha.symm)
    simp [hside, tail, head, polygonLower_vertices, ha, this]
  · show polygonVertex Γ Γ' P C (side a).1 (0 + 2) = _
    rw [zero_add, hside, (polygonLower_vertices _ _).2.2, add_comm (Γ.head a)]
  · simp only [hside, polygonLabel_lower]
  · ext ⟨t, k⟩
    rw [h.isFanTriangulation.mem_sidesAlong_rim, Finset.mem_image]
    have hea := hedge a ha
    simp only [hside, tail, head] at hea
    rw [show (0 : Fin 3) + 1 = 1 from rfl] at hea
    rw [hea]
    constructor
    · rintro ⟨rfl, hx⟩
      rcases polygonTriangle_cases Γ Γ' t with ⟨⟨b, x⟩, rfl⟩ | ⟨⟨b, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
        simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at hx <;>
        (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
        simp at hx <;> try norm_num at hx
      · exact ⟨b, PlaneWeb.mem_segmentsThrough.2 (Or.inl hx), by simp only [hside, if_pos hx]⟩
      · have : Γ.tail b ≠ p := fun e => Γ.tail_ne_head b (e.trans hx.symm)
        exact ⟨b, PlaneWeb.mem_segmentsThrough.2 (Or.inr hx), by simp only [hside, if_neg this]⟩
    · rintro ⟨b, hb, hx⟩
      rw [← congrArg Prod.fst hx]
      exact ⟨(congrArg Prod.snd hx).symm, hedge b hb⟩

open Classical in
/-- An upright edge under a point of the second web carries the walls there. -/
theorem edgeShape_upperUpright (e : Fin Γ'.numEdges) (j : Fin 4) (hj : j = 1 ∨ j = 3) :
    EdgeShape (polygonVertex Γ Γ' P C) (polygonLabel Γ Γ' n m)
      (polygonUpper Γ Γ' n (e, j), 0) := by
  set p := if j = 3 then Γ'.tail e else Γ'.head e with hp
  set side : Fin Γ'.numEdges → Fin (polygonSize Γ Γ' n) × Fin 3 := fun a =>
    (polygonUpper Γ Γ' n (a, if Γ'.tail a = p then 3 else 1), 0) with hside
  have he : side e = (polygonUpper Γ Γ' n (e, j), 0) := by
    rcases hj with rfl | rfl <;> simp [hside, hp, Γ'.tail_ne_head e]
  have hedge : ∀ a ∈ Γ'.segmentsThrough p,
      s(tail (polygonVertex Γ Γ' P C) (side a), head (polygonVertex Γ Γ' P C) (side a)) =
        s((p, (1 : ℝ)), (p, 1 / 2)) := fun a ha => by
    by_cases ht : Γ'.tail a = p
    · simp [hside, tail, head, polygonUpper_vertices, ht]
    · simp [hside, tail, head, polygonUpper_vertices, ht,
        (PlaneWeb.mem_segmentsThrough.1 ha).resolve_left ht]
  rw [← he]
  have hm : e ∈ Γ'.segmentsThrough p := by
    refine PlaneWeb.mem_segmentsThrough.2 ?_
    rw [hp]
    split_ifs <;> simp
  refine edgeShape_vertical Γ' (z₀ := 1 / 2) (z₁ := 1) (zc := (1 + 1 / 2) / 2) (by norm_num) side
    (fun a b hab => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => ?_) (fun a _ => ?_)
    (fun a ha => ?_) hm
  · have := @polygonTriangle_inj n Γ Γ' (Sum.inr (Sum.inl (a, _))) (Sum.inr (Sum.inl (b, _)))
      (congrArg Prod.fst hab)
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.1
  · simp [hside, tail, head, polygonUpper_vertices, ha]
  · have : Γ'.tail a ≠ p := fun e => Γ'.tail_ne_head a (e.trans ha.symm)
    simp [hside, tail, head, polygonUpper_vertices, ha, this]
  · show polygonVertex Γ Γ' P C (side a).1 (0 + 2) = _
    rw [zero_add, hside, (polygonUpper_vertices _ _).2.2]
  · simp only [hside, polygonLabel_upper]
  · ext ⟨t, k⟩
    rw [h.isFanTriangulation.mem_sidesAlong_rim, Finset.mem_image]
    have hea := hedge a ha
    simp only [hside, tail, head] at hea
    rw [show (0 : Fin 3) + 1 = 1 from rfl] at hea
    rw [hea]
    constructor
    · rintro ⟨rfl, hx⟩
      rcases polygonTriangle_cases Γ Γ' t with ⟨⟨b, x⟩, rfl⟩ | ⟨⟨b, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
        simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at hx <;>
        (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
        simp at hx <;> try norm_num at hx
      · have : Γ'.tail b ≠ p := fun e => Γ'.tail_ne_head b (e.trans hx.symm)
        exact ⟨b, PlaneWeb.mem_segmentsThrough.2 (Or.inr hx), by simp only [hside, if_neg this]⟩
      · exact ⟨b, PlaneWeb.mem_segmentsThrough.2 (Or.inl hx), by simp only [hside, if_pos hx]⟩
    · rintro ⟨b, hb, hx⟩
      rw [← congrArg Prod.fst hx]
      exact ⟨(congrArg Prod.snd hx).symm, hedge b hb⟩

open Classical in
/-- The thicknesses along an edge of the middle plane balance. -/
theorem balance_middle {t : Fin (polygonSize Γ Γ' n)} {p q : ℝ × ℝ}
    (h₀ : polygonVertex Γ Γ' P C t 0 = (p, 1 / 2)) (h₁ : polygonVertex Γ Γ' P C t 1 = (q, 1 / 2)) :
    ∑ x ∈ sidesAlong (polygonVertex Γ Γ' P C) (t, 0),
      (if tail (polygonVertex Γ Γ' P C) x = tail (polygonVertex Γ Γ' P C) (t, 0) then
        (polygonLabel Γ Γ' n m x.1 : ℤ) else -(polygonLabel Γ Γ' n m x.1 : ℤ)) = 0 := by
  have hpq : p ≠ q := fun e => h.isFanTriangulation.tail_ne_head t (by rw [h₀, h₁, e])
  set side : Fin Γ.numEdges ⊕ (Fin Γ'.numEdges ⊕ Fin n) → Fin (polygonSize Γ Γ' n) × Fin 3 :=
    fun i => (Sum.elim (fun a => polygonLower Γ Γ' n (a, 2))
      (Sum.elim (fun b => polygonUpper Γ Γ' n (b, 2)) (polygonMembrane Γ Γ')) i, 0) with hside
  set SL := Finset.univ.filter fun a => s(Γ.tail a, Γ.head a) = s(p, q) with hSL
  set SU := Finset.univ.filter fun b => s(Γ'.tail b, Γ'.head b) = s(p, q) with hSU
  set SM := Finset.univ.filter fun k => s(P k, P (k + 1)) = s(p, q) with hSM
  have hinj : Function.Injective side := by
    intro i i' e
    have e' := congrArg Prod.fst e
    rcases i with a | a | a <;> rcases i' with b | b | b <;>
      simp only [hside, Sum.elim_inl, Sum.elim_inr] at e'
    all_goals first
      | exact absurd (@polygonTriangle_inj n Γ Γ' (Sum.inl (a, 2)) (Sum.inr (Sum.inl (b, 2))) e')
          (by simp)
      | exact absurd (@polygonTriangle_inj n Γ Γ' (Sum.inl (a, 2)) (Sum.inr (Sum.inr b)) e')
          (by simp)
      | exact absurd (@polygonTriangle_inj n Γ Γ' (Sum.inr (Sum.inl (a, 2))) (Sum.inr (Sum.inr b))
          e') (by simp)
      | exact absurd (@polygonTriangle_inj n Γ Γ' (Sum.inr (Sum.inl (a, 2))) (Sum.inl (b, 2)) e')
          (by simp)
      | exact absurd (@polygonTriangle_inj n Γ Γ' (Sum.inr (Sum.inr a)) (Sum.inl (b, 2)) e')
          (by simp)
      | exact absurd (@polygonTriangle_inj n Γ Γ' (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl (b, 2)))
          e') (by simp)
      | simpa using @polygonTriangle_inj n Γ Γ' (Sum.inl (a, 2)) (Sum.inl (b, 2)) e'
      | simpa using @polygonTriangle_inj n Γ Γ' (Sum.inr (Sum.inl (a, 2)))
          (Sum.inr (Sum.inl (b, 2))) e'
      | simpa using @polygonTriangle_inj n Γ Γ' (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) e'
  have hA : sidesAlong (polygonVertex Γ Γ' P C) (t, 0) =
      (SL.disjSum (SU.disjSum SM)).image side := by
    ext ⟨u, k⟩
    rw [h.isFanTriangulation.mem_sidesAlong_rim, h₀, h₁, Finset.mem_image]
    constructor
    · rintro ⟨rfl, hx⟩
      rcases polygonTriangle_cases Γ Γ' u with ⟨⟨b, x⟩, rfl⟩ | ⟨⟨b, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
        simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at hx <;>
        (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
        simp at hx <;> try norm_num at hx
      · exact ⟨Sum.inl b, Finset.inl_mem_disjSum.2 (by simp [hSL, hx]), rfl⟩
      · refine ⟨Sum.inr (Sum.inl b), Finset.inr_mem_disjSum.2
          (Finset.inl_mem_disjSum.2 ?_), rfl⟩
        simp [hSU]
        tauto
      · exact ⟨Sum.inr (Sum.inr x), Finset.inr_mem_disjSum.2
          (Finset.inr_mem_disjSum.2 (by simp [hSM, hx])), rfl⟩
    · rintro ⟨i, hi, e⟩
      rcases i with b | b | b <;>
        simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, hSL, hSU, hSM,
          Finset.mem_filter, Finset.mem_univ, true_and] at hi <;>
        simp only [hside, Prod.mk.injEq, Sum.elim_inl, Sum.elim_inr] at e <;>
        obtain ⟨rfl, rfl⟩ := e <;> refine ⟨rfl, ?_⟩ <;>
        simp [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at hi ⊢ <;>
        tauto
  rw [hA, Finset.sum_image fun i _ i' _ e => hinj e, Finset.sum_disjSum, Finset.sum_disjSum]
  have htail : tail (polygonVertex Γ Γ' P C) (t, 0) = (p, (1 / 2 : ℝ)) := h₀
  simp only [hside, Sum.elim_inl, Sum.elim_inr, tail, polygonLower_vertices, polygonUpper_vertices,
    polygonMembrane_vertices, polygonLabel_lower, polygonLabel_upper, polygonLabel_membrane,
    Matrix.cons_val, Prod.mk.injEq, and_true, h₀]
  have flow : ∀ Δ : PlaneWeb, Δ.netFlow p q =
      ∑ a ∈ Finset.univ.filter fun a => s(Δ.tail a, Δ.head a) = s(p, q),
        if Δ.tail a = p then (Δ.thickness a : ℤ) else -(Δ.thickness a : ℤ) := fun Δ => by
    rw [PlaneWeb.netFlow, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := Δ.tail_ne_head a
    simp only [Sym2.eq_iff]
    split_ifs <;> simp_all
  have hL : ∑ a ∈ SL, (if Γ.tail a = p then (Γ.thickness a : ℤ) else -(Γ.thickness a : ℤ)) =
      Γ.netFlow p q := (flow Γ).symm
  have hU : ∑ b ∈ SU, (if Γ'.head b = p then (Γ'.thickness b : ℤ) else -(Γ'.thickness b : ℤ)) =
      -Γ'.netFlow p q := by
    rw [flow, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have := Γ'.tail_ne_head b
    simp only [Finset.mem_filter, Sym2.eq_iff, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e', hpq.symm]
  have hM : ∑ k ∈ SM, (if P k = p then (m : ℤ) else -(m : ℤ)) = (m : ℤ) *
      (((Finset.univ.filter fun k => P k = p ∧ P (k + 1) = q).card : ℤ) -
        (Finset.univ.filter fun k => P k = q ∧ P (k + 1) = p).card) := by
    rw [hSM, Finset.sum_filter, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
      Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Sym2.eq_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases e₁ : P k = p ∧ P (k + 1) = q
    · simp [e₁.1, e₁.2, hpq, hpq.symm]
    · by_cases e₂ : P k = q ∧ P (k + 1) = p
      · simp [e₂.1, e₂.2, hpq, hpq.symm]
      · simp [e₁, e₂]
  rw [hL, hU, hM]
  linarith [h.step p q]

/-- An edge of the middle plane carries walls and membrane that balance. -/
theorem edgeShape_middle {t : Fin (polygonSize Γ Γ' n)} {p q : ℝ × ℝ}
    (h₀ : polygonVertex Γ Γ' P C t 0 = (p, 1 / 2)) (h₁ : polygonVertex Γ Γ' P C t 1 = (q, 1 / 2)) :
    EdgeShape (polygonVertex Γ Γ' P C) (polygonLabel Γ Γ' n m) (t, 0) := by
  classical
  have hfan := h.isFanTriangulation
  set V := polygonVertex Γ Γ' P C
  set AL : (ℝ × ℝ) × ℝ := ((1 / 2 : ℝ) • (p + q), (0 + 1 / 2) / 2) with hAL
  set AU : (ℝ × ℝ) × ℝ := ((1 / 2 : ℝ) • (p + q), (1 + 1 / 2) / 2) with hAU
  set AM : (ℝ × ℝ) × ℝ := (C, 1 / 2) with hAM
  have hside : ∀ x ∈ sidesAlong V (t, 0), x.2 = 0 ∧
      ((V x.1 0 = (p, 1 / 2) ∧ V x.1 1 = (q, 1 / 2)) ∨
        (V x.1 0 = (q, 1 / 2) ∧ V x.1 1 = (p, 1 / 2))) := fun x hx => by
    obtain ⟨hk, he⟩ := (hfan.mem_sidesAlong_rim t x).1 hx
    rw [h₀, h₁] at he
    exact ⟨hk, Sym2.eq_iff.1 he⟩
  have hapex : ∀ x ∈ sidesAlong V (t, 0), (V x.1 2 = AL ∨ V x.1 2 = AU ∨ V x.1 2 = AM) ∧
      (V x.1 2 = AM → ∃ k, s(P k, P (k + 1)) = s(p, q)) := fun x hx => by
    obtain ⟨-, he⟩ := hside x hx
    rcases polygonTriangle_cases Γ Γ' x.1 with ⟨⟨b, y⟩, e⟩ | ⟨⟨b, y⟩, e⟩ | ⟨y, e⟩ <;>
      rw [e] at he ⊢ <;>
      simp only [V, polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices]
        at he ⊢ <;>
      (try rcases fin4_eq y with rfl | rfl | rfl | rfl) <;> simp at he <;> try norm_num at he
    · refine ⟨Or.inl ?_, fun e' => ?_⟩
      · rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [hAL, e₁, e₂]
        rw [add_comm q p]
      · have := congrArg Prod.snd e'
        norm_num [hAM] at this
    · refine ⟨Or.inr (Or.inl ?_), fun e' => ?_⟩
      · rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [hAU, e₁, e₂]
        rw [add_comm q p]
      · have := congrArg Prod.snd e'
        norm_num [hAM] at this
    · exact ⟨Or.inr (Or.inr rfl), fun _ => ⟨y, Sym2.eq_iff.2 he⟩⟩
  have hapexinj : ∀ x ∈ sidesAlong V (t, 0), ∀ y ∈ sidesAlong V (t, 0),
      V x.1 2 = V y.1 2 → x = y := fun x hx y hy e => by
    obtain ⟨hx₂, hxe⟩ := hside x hx
    obtain ⟨hy₂, hye⟩ := hside y hy
    refine Prod.ext ?_ (hx₂.trans hy₂.symm)
    rcases hxe with hxe | hxe <;> rcases hye with hye | hye
    · exact hfan.tail_inj e (hxe.1.trans hye.1.symm)
    · exact absurd (hye.2.trans hxe.1.symm) (hfan.no_turn_back e (hye.1.trans hxe.2.symm))
    · exact absurd (hye.2.trans hxe.1.symm) (hfan.no_turn_back e (hye.1.trans hxe.2.symm))
    · exact hfan.tail_inj e (hxe.1.trans hye.1.symm)
  refine edgeShape_of_balance hfan.vertex_injective h.label_pos (t, 0) ?_ (h.balance_middle h₀ h₁)
    fun a b c hA hab hbc hac => ?_
  · refine le_trans (Finset.card_le_card_of_injOn (t := {AL, AU, AM}) (fun x => V x.1 2)
      (fun x hx => ?_) fun x hx y hy e => hapexinj x hx y hy e) Finset.card_le_three
    simpa using (hapex x hx).1
  have ha : a ∈ sidesAlong V (t, 0) := by simp [hA]
  have hb : b ∈ sidesAlong V (t, 0) := by simp [hA]
  have hc : c ∈ sidesAlong V (t, 0) := by simp [hA]
  have nab : V a.1 2 ≠ V b.1 2 := fun e => hab (hapexinj a ha b hb e)
  have nbc : V b.1 2 ≠ V c.1 2 := fun e => hbc (hapexinj b hb c hc e)
  have nac : V a.1 2 ≠ V c.1 2 := fun e => hac (hapexinj a ha c hc e)
  obtain ⟨k, hk⟩ : ∃ k, s(P k, P (k + 1)) = s(p, q) := by
    rcases (hapex a ha).1 with ea | ea | ea <;> rcases (hapex b hb).1 with eb | eb | eb <;>
      rcases (hapex c hc).1 with ec | ec | ec <;> first
        | exact (hapex a ha).2 ea
        | exact (hapex b hb).2 eb
        | exact (hapex c hc).2 ec
        | exact absurd (ea.trans eb.symm) nab
        | exact absurd (eb.trans ec.symm) nbc
        | exact absurd (ea.trans ec.symm) nac
  have hD : det2 (q - p) (C - p) ≠ 0 ∧ det2 (p - q) (C - q) ≠ 0 := by
    constructor <;> intro e <;> apply h.centre_side k <;>
      rcases Sym2.eq_iff.1 hk with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      rw [e₁, e₂] <;> simp only [det2, Prod.fst_sub, Prod.snd_sub] at e ⊢ <;> linarith
  obtain ⟨hka, hxe⟩ := hside a ha
  obtain ⟨hkb, -⟩ := hside b hb
  obtain ⟨hkc, -⟩ := hside c hc
  obtain ⟨a, ka⟩ := a
  obtain ⟨b, kb⟩ := b
  obtain ⟨c, kc⟩ := c
  simp only at hka hkb hkc hxe nab nbc nac ⊢
  subst hka hkb hkc
  simp only [tail, head, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  have hD' : ∀ {u w}, V a 0 = (u, 1 / 2) → V a 1 = (w, 1 / 2) →
      (1 / 2 : ℝ) • (p + q) = (1 / 2 : ℝ) • (u + w) →
      det2 (u - w) (C - w) ≠ 0 →
      (RightHandOrder (V a 0 - V a 1) (AL - V a 1) (AU - V a 1) (AM - V a 1) ∨
        RightHandOrder (V a 0 - V a 1) (AL - V a 1) (AM - V a 1) (AU - V a 1)) := by
    intro u w e₀ e₁ emid hdet
    have k₀ : V a 0 - V a 1 = (u - w, 0) := by rw [e₀, e₁]; simp
    have k₁ : AL - V a 1 = ((1 / 2 : ℝ) • (u - w), -(1 / 4)) := by
      rw [hAL, e₁, emid]; ext <;> simp <;> ring
    have k₂ : AU - V a 1 = ((1 / 2 : ℝ) • (u - w), -(-(1 / 4))) := by
      rw [hAU, e₁, emid]; ext <;> simp <;> ring
    have k₃ : AM - V a 1 = (C - w, 0) := by rw [hAM, e₁]; simp
    rw [k₀, k₁, k₂, k₃]
    exact rightHandOrder_horizontal_or (by norm_num) hdet
  have key := hxe.elim (fun e => hD' e.1 e.2 rfl hD.2)
    fun e => hD' e.1 e.2 (by rw [add_comm p q]) hD.1
  have A₁ := (hapex _ ha).1
  have B₁ := (hapex _ hb).1
  have C₁ := (hapex _ hc).1
  simp only at A₁ B₁ C₁
  rcases A₁ with ea | ea | ea <;> rcases B₁ with eb | eb | eb <;>
    rcases C₁ with ec | ec | ec <;>
    first
      | exact absurd (ea.trans eb.symm) nab
      | exact absurd (eb.trans ec.symm) nbc
      | exact absurd (ea.trans ec.symm) nac
      | (rw [ea, eb, ec]
         rcases key with r | r <;> first
           | exact Or.inl r
           | exact Or.inl r.rotate
           | exact Or.inl r.rotate.rotate
           | exact Or.inr r
           | exact Or.inr r.rotate
           | exact Or.inr r.rotate.rotate)

/-- Every edge is that of a foam. -/
theorem edgeShape (s : Fin (polygonSize Γ Γ' n) × Fin 3) :
    EdgeShape (polygonVertex Γ Γ' P C) (polygonLabel Γ Γ' n m) s := by
  refine h.isFanTriangulation.edgeShape_of_rims (fun t => ?_) s
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · obtain rfl | hj | rfl : j = 0 ∨ (j = 1 ∨ j = 3) ∨ j = 2 := by omega
    · exact h.edgeShape_bottom e
    · exact h.edgeShape_lowerUpright e j hj
    · exact h.edgeShape_middle (p := Γ.tail e) (q := Γ.head e)
        (by simp [polygonLower_vertices]) (by simp [polygonLower_vertices])
  · obtain rfl | hj | rfl : j = 0 ∨ (j = 1 ∨ j = 3) ∨ j = 2 := by omega
    · exact h.edgeShape_top e
    · exact h.edgeShape_upperUpright e j hj
    · exact h.edgeShape_middle (p := Γ'.head e) (q := Γ'.tail e)
        (by simp [polygonUpper_vertices]) (by simp [polygonUpper_vertices])
  · exact h.edgeShape_middle (p := P j) (q := P (j + 1))
      (by simp [polygonMembrane_vertices]) (by simp [polygonMembrane_vertices])

/-- The laws at bindings and the right-hand rule hold for the cyclic orders of the right-hand
rule. -/
theorem isRightHanded :
    Triangulation.IsRightHanded (polygonVertex Γ Γ' P C)
      (rightHandNext (polygonVertex Γ Γ' P C)) where
  vertex_injective := h.vertex_injective
  prev_of_binding := next_of_binding_of_edgeShape h.vertex_injective h.edgeShape
  exists_thick := exists_thick_of_edgeShape h.vertex_injective h.edgeShape
  order s hs := (thick_of_edgeShape h.vertex_injective h.edgeShape s hs).2

end IsFlowStep

end GlFoam
