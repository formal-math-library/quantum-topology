/-
The points of a straight foam of a web, moved along a move that respects levels.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StripWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamEmbedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepMiddle
import Mathlib.Logic.Equiv.Fintype

/-!
# The points of the foam of a move

The straight foam of a web as its own subdivision has three layers of walls.  A move that respects
levels is applied to its two upper levels, and each centre is sent to the mean of the corners of
its wall; this is injective, so it extends to a permutation of space.

* `GlFoam.moveCell`, `GlFoam.straightVertex_eq`: the layers, segments and sides of the triangles.
* `GlFoam.IsLevelMove.movePerm`: the permutation of space.
* `GlFoam.IsLevelMove.movePerm_vertex`: the moved triangles are those of slanted walls.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb}

/-- The layer, the segment and the side in the fan of a cell of the straight foam of a web. -/
def moveCell (Γ : PlaneWeb) : SubdivisionCell Γ Γ → Fin 3 × Fin Γ.numEdges × Fin 4
  | .inl (e, j) => (0, e, j)
  | .inr (.inl (e, j)) => (2, e, j + 2)
  | .inr (.inr (.inl (e, j))) => (1, e, frameIndex j)
  | .inr (.inr (.inr e)) => (1, e, 2)

/-- The height of one of the four levels. -/
noncomputable def moveLevel (m : Fin 4) : ℝ := (m.val : ℝ) / 3

/-- The levels are ordered. -/
theorem moveLevel_lt (l : Fin 3) : moveLevel l.castSucc < moveLevel l.succ := by
  fin_cases l <;> norm_num [moveLevel]

/-- The straight foam consists of the upright walls of three layers. -/
theorem straightVertex_eq (i : SubdivisionCell Γ Γ) :
    subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ i) =
      Γ.stripOver id id (moveLevel (moveCell Γ i).1.castSucc) (moveLevel (moveCell Γ i).1.succ)
        (moveCell Γ i).2.1 (moveCell Γ i).2.2 := by
  simp only [PlaneWeb.stripOver, id_eq, stripFan_wall]
  rcases i with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · rw [subdivisionVertex_lower]
    simp [moveCell, moveLevel, subdivisionLevel, fanStart, fanFinish]
  · rw [subdivisionVertex_upper, moveCell, collarFan_reverse]
    simp [moveLevel, subdivisionLevel, fanStart, fanFinish]
  · rw [subdivisionVertex_frame]
    simp [moveCell, moveLevel, subdivisionLevel, fanStart, fanFinish]
  · rw [subdivisionVertex_cell]
    funext k
    fin_cases k <;> simp [moveCell, moveLevel, subdivisionLevel, rimTail, rimHead, fanStart,
      fanFinish, fanApex, cellFan, collarFan, PlaneWeb.segmentMiddle, add_comm]

/-- The maps on the four levels. -/
def layerMove (f : ℝ × ℝ → ℝ × ℝ) : Fin 4 → ℝ × ℝ → ℝ × ℝ := ![id, id, f, f]

/-- The centre of the moved wall over a segment in one of the layers. -/
noncomputable def moveCentre (Γ : PlaneWeb) (f : ℝ × ℝ → ℝ × ℝ) (l : Fin 3)
    (e : Fin Γ.numEdges) : ℝ × ℝ :=
  (stripCentre (layerMove f l.castSucc (Γ.head e)) (layerMove f l.castSucc (Γ.tail e))
    (layerMove f l.succ (Γ.head e)) (layerMove f l.succ (Γ.tail e)) 0 0).1

/-- The motion of the points: at the levels by the maps of the levels, at the middle heights of
the layers from the middles of segments to the centres of the moved walls. -/
noncomputable def movePoint (Γ : PlaneWeb) (f : ℝ × ℝ → ℝ × ℝ) (v : (ℝ × ℝ) × ℝ) :
    (ℝ × ℝ) × ℝ :=
  if v.2 = 1 / 6 then (Function.extend Γ.segmentMiddle (moveCentre Γ f 0) id v.1, v.2)
  else if v.2 = 1 / 2 then (Function.extend Γ.segmentMiddle (moveCentre Γ f 1) id v.1, v.2)
  else if v.2 = 5 / 6 then (Function.extend Γ.segmentMiddle (moveCentre Γ f 2) id v.1, v.2)
  else if v.2 < 1 / 2 then v else (f v.1, v.2)

/-- A point at one of the levels. -/
theorem movePoint_level (f : ℝ × ℝ → ℝ × ℝ) (m : Fin 4) (p : ℝ × ℝ) :
    movePoint Γ f (p, moveLevel m) = (layerMove f m p, moveLevel m) := by
  fin_cases m <;> norm_num [movePoint, moveLevel, layerMove]

/-- Heights are kept. -/
theorem movePoint_snd (f : ℝ × ℝ → ℝ × ℝ) (v : (ℝ × ℝ) × ℝ) : (movePoint Γ f v).2 = v.2 := by
  unfold movePoint
  split_ifs <;> rfl

/-- A centre. -/
theorem movePoint_centre (f : ℝ × ℝ → ℝ × ℝ) (l : Fin 3) (e : Fin Γ.numEdges) :
    movePoint Γ f
        (Γ.segmentMiddle e, (moveLevel l.castSucc + moveLevel l.succ) / 2) =
      (moveCentre Γ f l e, (moveLevel l.castSucc + moveLevel l.succ) / 2) := by
  have hx := fun g : Fin Γ.numEdges → ℝ × ℝ =>
    Γ.segmentMiddle_injective.extend_apply g id e
  fin_cases l <;> norm_num [movePoint, moveLevel, hx]
  rfl

/-- A moved upright wall is a slanted one. -/
theorem movePoint_stripOver (f : ℝ × ℝ → ℝ × ℝ) (l : Fin 3) (e : Fin Γ.numEdges) (q : Fin 4)
    (k : Fin 3) :
    movePoint Γ f (Γ.stripOver id id (moveLevel l.castSucc) (moveLevel l.succ) e q k) =
      Γ.stripOver (layerMove f l.castSucc) (layerMove f l.succ) (moveLevel l.castSucc)
        (moveLevel l.succ) e q k := by
  have corner : ∀ j, movePoint Γ f
      (stripCorner (Γ.head e) (Γ.tail e) (Γ.head e) (Γ.tail e) (moveLevel l.castSucc)
        (moveLevel l.succ) j) =
      stripCorner (layerMove f l.castSucc (Γ.head e)) (layerMove f l.castSucc (Γ.tail e))
        (layerMove f l.succ (Γ.head e)) (layerMove f l.succ (Γ.tail e)) (moveLevel l.castSucc)
        (moveLevel l.succ) j := fun j => by
    fin_cases j <;> exact movePoint_level f _ _
  fin_cases k
  · exact corner q
  · exact corner (q + 1)
  · show movePoint Γ f (stripCentre (Γ.head e) (Γ.tail e) (Γ.head e) (Γ.tail e) _ _) = _
    have hm : (1 / 4 : ℝ) • (Γ.head e + Γ.tail e + Γ.tail e + Γ.head e) = Γ.segmentMiddle e := by
      simp only [PlaneWeb.segmentMiddle]
      module
    rw [stripCentre, hm, movePoint_centre]
    rfl

namespace IsLevelMove

open PlaneWeb (level lowEnd highEnd low_high_cases ext_level)

variable {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} {f : ℝ × ℝ → ℝ × ℝ} {ε : ℝ}
  (h : IsLevelMove Γ Γ' σ f ε)
include h

/-- Standing still respects levels. -/
theorem identity : IsLevelMove Γ Γ (Equiv.refl _) id ε :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, h.level_ne, h.consecutive,
    fun _ _ _ _ => ⟨Iff.rfl, fun _ => Iff.rfl⟩⟩

/-- Every level is moved by a move. -/
theorem exists_layerMove (m : Fin 4) :
    ∃ Γ₁, ∃ σ₁, IsLevelMove Γ Γ₁ σ₁ (layerMove f m) ε := by
  fin_cases m
  exacts [⟨_, _, h.identity⟩, ⟨_, _, h.identity⟩, ⟨_, _, h⟩, ⟨_, _, h⟩]

omit h in
/-- The vertices of the straight foam. -/
theorem straight_points_cases {v : (ℝ × ℝ) × ℝ}
    (hv : v ∈ Triangulation.points (subdivisionVertex Γ Γ id false)) :
    (∃ p ∈ Γ.points, ∃ m, v = (p, moveLevel m)) ∨
      ∃ (l : Fin 3) (e : _),
        v = (Γ.segmentMiddle e, (moveLevel l.castSucc + moveLevel l.succ) / 2) := by
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ).surjective t
  have ht := PlaneWeb.tail_mem_points (Γ := Γ) (moveCell Γ i).2.1
  have hh := PlaneWeb.head_mem_points (Γ := Γ) (moveCell Γ i).2.1
  simp only [straightVertex_eq]
  generalize moveCell Γ i = c at *
  obtain ⟨l, e, q⟩ := c
  rcases mem_stripFan_cases (Set.mem_range_self (f := stripFan (Γ.head e) (Γ.tail e) (Γ.head e)
    (Γ.tail e) (moveLevel l.castSucc) (moveLevel l.succ) q) k) with ⟨j, hj⟩ | hj <;>
    simp only [PlaneWeb.stripOver, id_eq, hj]
  · refine Or.inl ?_
    fin_cases j
    exacts [⟨_, hh, _, rfl⟩, ⟨_, ht, _, rfl⟩, ⟨_, ht, _, rfl⟩, ⟨_, hh, _, rfl⟩]
  · refine Or.inr ⟨l, e, Prod.ext ?_ rfl⟩
    simp only [stripCentre, PlaneWeb.segmentMiddle]
    module

/-- Different vertices are moved to different points. -/
theorem movePoint_injOn :
    Set.InjOn (movePoint Γ f)
      (Triangulation.points (subdivisionVertex Γ Γ id false) : Set ((ℝ × ℝ) × ℝ)) := by
  intro v hv w hw he
  have hne : ∀ (m : Fin 4) (l : Fin 3),
      moveLevel m ≠ (moveLevel l.castSucc + moveLevel l.succ) / 2 := by
    intro m l
    fin_cases m <;> fin_cases l <;> norm_num [moveLevel]
  rcases straight_points_cases hv with ⟨p, hp, m, rfl⟩ | ⟨l, e, rfl⟩ <;>
    rcases straight_points_cases hw with ⟨p', hp', m', rfl⟩ | ⟨l', e', rfl⟩ <;>
    simp only [movePoint_level, movePoint_centre, Prod.mk.injEq] at he
  · obtain rfl : m = m' := Fin.ext (by
      have := he.2
      simp only [moveLevel] at this
      exact_mod_cast (div_left_inj' (by norm_num : (3 : ℝ) ≠ 0)).1 this)
    obtain ⟨Γ₁, σ₁, h₁⟩ := h.exists_layerMove m
    rw [h₁.injOn hp hp' he.1]
  · exact absurd he.2 (hne m l')
  · exact absurd he.2.symm (hne m' l)
  · obtain rfl : l = l' := by
      have := he.2
      fin_cases l <;> fin_cases l' <;> first
        | rfl
        | norm_num [moveLevel] at this
    obtain ⟨Γ₁, σ₁, h₁⟩ := h.exists_layerMove l.castSucc
    obtain ⟨Γ₂, σ₂, h₂⟩ := h.exists_layerMove l.succ
    have h4 := congrArg (fun x => (4 : ℝ) • x) he.1
    simp only [moveCentre, stripCentre, smul_smul] at h4
    norm_num at h4
    rw [h₁.stripCentre_inj h₂ h4]

/-- A permutation of space that moves the vertices of the straight foam. -/
noncomputable def movePerm : Equiv.Perm ((ℝ × ℝ) × ℝ) :=
  haveI : Finite {x // x ∈ Triangulation.points (subdivisionVertex Γ Γ id false)} := inferInstance
  Equiv.extendSubtype
    (q := fun y => y ∈
      (Triangulation.points (subdivisionVertex Γ Γ id false)).image (movePoint Γ f))
    (Equiv.ofBijective
      (fun x : {x // x ∈ Triangulation.points (subdivisionVertex Γ Γ id false)} =>
        (⟨movePoint Γ f x, Finset.mem_image_of_mem _ x.2⟩ :
          {y // y ∈ (Triangulation.points (subdivisionVertex Γ Γ id false)).image (movePoint Γ f)}))
      ⟨fun x y e => Subtype.ext (h.movePoint_injOn x.2 y.2 (congrArg Subtype.val e)),
        fun y => by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 y.2
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)

/-- The permutation moves the vertices as planned. -/
theorem movePerm_apply {v : (ℝ × ℝ) × ℝ}
    (hv : v ∈ Triangulation.points (subdivisionVertex Γ Γ id false)) :
    h.movePerm v = movePoint Γ f v := by
  rw [movePerm, Equiv.extendSubtype_apply_of_mem _ _ hv]
  rfl

/-- The moved triangles are those of slanted walls. -/
theorem movePerm_vertex (i : SubdivisionCell Γ Γ) :
    h.movePerm ∘ subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ i) =
      Γ.stripOver (layerMove f (moveCell Γ i).1.castSucc) (layerMove f (moveCell Γ i).1.succ)
        (moveLevel (moveCell Γ i).1.castSucc) (moveLevel (moveCell Γ i).1.succ)
        (moveCell Γ i).2.1 (moveCell Γ i).2.2 := by
  funext k
  rw [Function.comp_apply,
    h.movePerm_apply (Finset.mem_image.2 ⟨(subdivisionCell Γ Γ i, k), Finset.mem_univ _, rfl⟩)]
  rw [straightVertex_eq, movePoint_stripOver]

end IsLevelMove

end GlFoam
