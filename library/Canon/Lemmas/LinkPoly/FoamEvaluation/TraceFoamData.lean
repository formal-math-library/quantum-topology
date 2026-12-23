/-
The triangulation of the straight foam of a subdivision.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWalls
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarStar
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# The straight foam of a subdivision

Three layers of upright walls: fans of rectangles over the segments of a web and over those of a
subdivision of it next to the two planes, and between them over every segment of the web the fan
of a polygon, with the ends of the segment below and its pieces above.  It runs from the web to
the subdivision or, turned upside down, back.

* `GlFoam.SubdivisionCell`, `GlFoam.subdivisionVertex`, `GlFoam.subdivisionLabel`: the triangles,
  each a side of the rim of a fan with its centre, and their thicknesses.
-/

namespace GlFoam

open Triangulation

/-- The four levels, from the plane of the subdivided web. -/
noncomputable def subdivisionLevel (rev : Bool) (k : Fin 4) : ℝ :=
  cond rev (1 - (k.val : ℝ) / 3) ((k.val : ℝ) / 3)

variable (Γ Γ' : PlaneWeb) (parent : Fin Γ'.numEdges → Fin Γ.numEdges) (rev : Bool)

/-- The end at which a fan over a segment begins. -/
def fanStart (Δ : PlaneWeb) (rev : Bool) (e : Fin Δ.numEdges) : ℝ × ℝ :=
  cond rev (Δ.tail e) (Δ.head e)

/-- The other end of a segment. -/
def fanFinish (Δ : PlaneWeb) (rev : Bool) (e : Fin Δ.numEdges) : ℝ × ℝ :=
  cond rev (Δ.head e) (Δ.tail e)

/-- The fans: next to the plane of the subdivided web, next to that of the subdivision, and in the
middle layer. -/
abbrev SubdivisionFan : Type := Fin Γ.numEdges ⊕ Fin Γ'.numEdges ⊕ Fin Γ.numEdges

/-- The triangles, by the sides of the rims of the fans: four for a rectangle, three and one for
every piece for a polygon. -/
abbrev SubdivisionCell : Type :=
  (Fin Γ.numEdges × Fin 4) ⊕ (Fin Γ'.numEdges × Fin 4) ⊕ (Fin Γ.numEdges × Fin 3) ⊕
    Fin Γ'.numEdges

/-- The fan of a triangle. -/
def cellFan : SubdivisionCell Γ Γ' → SubdivisionFan Γ Γ'
  | .inl (e, _) => .inl e
  | .inr (.inl (e, _)) => .inr (.inl e)
  | .inr (.inr (.inl (e, _))) => .inr (.inr e)
  | .inr (.inr (.inr e)) => .inr (.inr (parent e))

/-- The centre of a fan. -/
noncomputable def fanApex : SubdivisionFan Γ Γ' → (ℝ × ℝ) × ℝ
  | .inl e => (Γ.segmentMiddle e, (subdivisionLevel rev 0 + subdivisionLevel rev 1) / 2)
  | .inr (.inl e) => (Γ'.segmentMiddle e, (subdivisionLevel rev 2 + subdivisionLevel rev 3) / 2)
  | .inr (.inr e) => (Γ.segmentMiddle e, (subdivisionLevel rev 1 + subdivisionLevel rev 2) / 2)

/-- The first end of the side of the rim of a triangle. -/
noncomputable def rimTail : SubdivisionCell Γ Γ' → (ℝ × ℝ) × ℝ
  | .inl (e, j) => ![(fanStart Γ rev e, subdivisionLevel rev 0),
      (fanFinish Γ rev e, subdivisionLevel rev 0), (fanFinish Γ rev e, subdivisionLevel rev 1),
      (fanStart Γ rev e, subdivisionLevel rev 1)] j
  | .inr (.inl (e, j)) => ![(fanFinish Γ' rev e, subdivisionLevel rev 3),
      (fanStart Γ' rev e, subdivisionLevel rev 3), (fanStart Γ' rev e, subdivisionLevel rev 2),
      (fanFinish Γ' rev e, subdivisionLevel rev 2)] j
  | .inr (.inr (.inl (e, j))) => ![(fanStart Γ rev e, subdivisionLevel rev 1),
      (fanFinish Γ rev e, subdivisionLevel rev 1), (fanStart Γ rev e, subdivisionLevel rev 2)] j
  | .inr (.inr (.inr e)) => (fanFinish Γ' rev e, subdivisionLevel rev 2)

/-- The second end of the side of the rim of a triangle. -/
noncomputable def rimHead : SubdivisionCell Γ Γ' → (ℝ × ℝ) × ℝ
  | .inl (e, j) => rimTail Γ Γ' rev (.inl (e, j + 1))
  | .inr (.inl (e, j)) => rimTail Γ Γ' rev (.inr (.inl (e, j + 1)))
  | .inr (.inr (.inl (e, j))) => ![(fanFinish Γ rev e, subdivisionLevel rev 1),
      (fanFinish Γ rev e, subdivisionLevel rev 2), (fanStart Γ rev e, subdivisionLevel rev 1)] j
  | .inr (.inr (.inr e)) => (fanStart Γ' rev e, subdivisionLevel rev 2)

/-- The number of triangles of the straight foam of a subdivision. -/
abbrev subdivisionSize : ℕ := Fintype.card (SubdivisionCell Γ Γ')

/-- The triangle of a cell. -/
noncomputable def subdivisionCell : SubdivisionCell Γ Γ' ≃ Fin (subdivisionSize Γ Γ') :=
  Fintype.equivFin _

/-- The triangles of the straight foam of a subdivision. -/
noncomputable def subdivisionVertex (t : Fin (subdivisionSize Γ Γ')) :
    Fin 3 → (ℝ × ℝ) × ℝ :=
  ![rimTail Γ Γ' rev ((subdivisionCell Γ Γ').symm t),
    rimHead Γ Γ' rev ((subdivisionCell Γ Γ').symm t),
    fanApex Γ Γ' rev (cellFan Γ Γ' parent ((subdivisionCell Γ Γ').symm t))]

/-- The thicknesses of the triangles. -/
noncomputable def subdivisionLabel (t : Fin (subdivisionSize Γ Γ')) : ℕ :=
  match (subdivisionCell Γ Γ').symm t with
  | .inl (e, _) => Γ.thickness e
  | .inr (.inl (e, _)) => Γ'.thickness e
  | .inr (.inr (.inl (e, _))) => Γ.thickness e
  | .inr (.inr (.inr e)) => Γ'.thickness e

variable {Γ Γ' parent rev}

/-- The vertices of the triangle of a cell. -/
theorem subdivisionVertex_cell (i : SubdivisionCell Γ Γ') :
    subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i) =
      ![rimTail Γ Γ' rev i, rimHead Γ Γ' rev i, fanApex Γ Γ' rev (cellFan Γ Γ' parent i)] := by
  simp only [subdivisionVertex, Equiv.symm_apply_apply]

/-- Different levels have different heights, and none is halfway between two neighbours. -/
theorem subdivisionLevel_ne :
    Function.Injective (subdivisionLevel rev) ∧
      ∀ k, subdivisionLevel rev k ≠ (subdivisionLevel rev 0 + subdivisionLevel rev 1) / 2 ∧
        subdivisionLevel rev k ≠ (subdivisionLevel rev 1 + subdivisionLevel rev 2) / 2 ∧
        subdivisionLevel rev k ≠ (subdivisionLevel rev 2 + subdivisionLevel rev 3) / 2 := by
  refine ⟨fun i j h => ?_, fun k => ?_⟩
  · cases rev <;> fin_cases i <;> fin_cases j <;> first | rfl | norm_num [subdivisionLevel] at h
  · cases rev <;> fin_cases k <;> norm_num [subdivisionLevel]

/-- Levels lie in the slab. -/
theorem subdivisionLevel_mem (k : Fin 4) : subdivisionLevel rev k ∈ Set.Icc (0 : ℝ) 1 := by
  cases rev <;> fin_cases k <;> norm_num [subdivisionLevel]

/-- The ends of a fan are those of its segment. -/
theorem fan_ends (Δ : PlaneWeb) (rev : Bool) (e : Fin Δ.numEdges) :
    fanStart Δ rev e ≠ fanFinish Δ rev e ∧
      ((fanStart Δ rev e = Δ.tail e ∧ fanFinish Δ rev e = Δ.head e) ∨
        (fanStart Δ rev e = Δ.head e ∧ fanFinish Δ rev e = Δ.tail e)) := by
  cases rev
  · exact ⟨(Δ.tail_ne_head e).symm, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨Δ.tail_ne_head e, Or.inl ⟨rfl, rfl⟩⟩

/-- The middle of the ends of a fan. -/
theorem fan_middle (Δ : PlaneWeb) (rev : Bool) (e : Fin Δ.numEdges) :
    (1 / 2 : ℝ) • (fanStart Δ rev e + fanFinish Δ rev e) = Δ.segmentMiddle e := by
  cases rev <;> simp [fanStart, fanFinish, PlaneWeb.segmentMiddle, add_comm]

/-- The ends of a side of a rim are at levels and differ. -/
theorem rim_levels (i : SubdivisionCell Γ Γ') :
    (∃ k, (rimTail Γ Γ' rev i).2 = subdivisionLevel rev k) ∧
      (∃ k, (rimHead Γ Γ' rev i).2 = subdivisionLevel rev k) ∧
      rimTail Γ Γ' rev i ≠ rimHead Γ Γ' rev i := by
  have hinj := (subdivisionLevel_ne (rev := rev)).1
  rcases i with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · fin_cases j <;> refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩ <;>
      simp [rimTail, rimHead, hinj.eq_iff, (fan_ends Γ rev e).1, (fan_ends Γ rev e).1.symm]
  · fin_cases j <;> refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩ <;>
      simp [rimTail, rimHead, hinj.eq_iff, (fan_ends Γ' rev e).1, (fan_ends Γ' rev e).1.symm]
  · fin_cases j <;> refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩ <;>
      simp [rimTail, rimHead, hinj.eq_iff, (fan_ends Γ rev e).1]
  · exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by simp [rimTail, rimHead, (fan_ends Γ' rev e).1.symm]⟩

/-- A centre is at no level. -/
theorem fanApex_ne_level (u : SubdivisionFan Γ Γ') (k : Fin 4) :
    (fanApex Γ Γ' rev u).2 ≠ subdivisionLevel rev k := by
  obtain ⟨h₀, h₁, h₂⟩ := (subdivisionLevel_ne (rev := rev)).2 k
  rcases u with e | e | e
  exacts [h₀.symm, h₂.symm, h₁.symm]

/-- The centres differ. -/
theorem fanApex_injective : Function.Injective (fanApex Γ Γ' rev) := by
  rintro (e | e | e) (e' | e' | e') h <;> simp only [fanApex, Prod.mk.injEq] at h
  all_goals first
    | (exfalso; have := h.2; cases rev <;> norm_num [subdivisionLevel] at this; done)
    | rw [Γ.segmentMiddle_injective h.1]
    | rw [Γ'.segmentMiddle_injective h.1]

/-- The rim is away from the centres. -/
theorem fanApex_ne_rim (u : SubdivisionFan Γ Γ') (i : SubdivisionCell Γ Γ') :
    fanApex Γ Γ' rev u ≠ rimTail Γ Γ' rev i ∧ fanApex Γ Γ' rev u ≠ rimHead Γ Γ' rev i := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, -⟩ := rim_levels (rev := rev) i
  exact ⟨fun h => fanApex_ne_level u k ((congrArg Prod.snd h).trans hk),
    fun h => fanApex_ne_level u l ((congrArg Prod.snd h).trans hl)⟩

/-- The vertices of a triangle differ. -/
theorem subdivisionVertex_injective (t : Fin (subdivisionSize Γ Γ')) :
    Function.Injective (subdivisionVertex Γ Γ' parent rev t) := by
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  have h₁ := (rim_levels (rev := rev) i).2.2
  obtain ⟨h₂, h₃⟩ := fanApex_ne_rim (rev := rev) (cellFan Γ Γ' parent i) i
  rw [subdivisionVertex_cell]
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- The vertices lie in the slab. -/
theorem subdivision_mem_slab (v : (ℝ × ℝ) × ℝ)
    (hv : v ∈ points (subdivisionVertex Γ Γ' parent rev)) : v.2 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -⟩ := rim_levels (rev := rev) i
  rw [subdivisionVertex_cell]
  fin_cases k
  · simpa [ha] using subdivisionLevel_mem a
  · simpa [hb] using subdivisionLevel_mem b
  · show (fanApex Γ Γ' rev (cellFan Γ Γ' parent i)).2 ∈ _
    rcases cellFan Γ Γ' parent i with e | e | e <;>
      cases rev <;> norm_num [fanApex, subdivisionLevel]

/-- Thicknesses are positive. -/
theorem subdivisionLabel_pos (t : Fin (subdivisionSize Γ Γ')) :
    0 < subdivisionLabel Γ Γ' t := by
  unfold subdivisionLabel
  rcases (subdivisionCell Γ Γ').symm t with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  all_goals first | exact Γ.thickness_pos e | exact Γ'.thickness_pos e

end GlFoam
