/-
The straight foams between a web and a subdivision of it.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamLinks
import Canon.LinkPoly.FoamEvaluation.Slab

/-!
# The straight foams of a subdivision

The triangulation of the straight walls over a subdivided web, with decorations one, is a foam from
the web to its subdivision and, upside down, one back.

* `GlFoam.IsSubdivision.straightFoam`: the foam without its place between the webs.
* `GlFoam.IsSubdivision.downFoam`, `GlFoam.IsSubdivision.upFoam`: from the web to the subdivision
  and back.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges} {rev : Bool}

/-- The triangles over a segment of the web next to its plane. -/
noncomputable def subdivisionLowerFan (Γ Γ' : PlaneWeb) (x : Fin Γ.numEdges × Fin 4) :
    Fin (subdivisionSize Γ Γ') :=
  subdivisionCell Γ Γ' (.inl x)

/-- The triangles over a segment of the subdivision next to its plane. -/
noncomputable def subdivisionUpperFan (Γ Γ' : PlaneWeb) (x : Fin Γ'.numEdges × Fin 4) :
    Fin (subdivisionSize Γ Γ') :=
  subdivisionCell Γ Γ' (.inr (.inl x))

/-- A vertex at an outer level is one of a triangle next to that plane. -/
theorem exists_fan_of_level {t : Fin (subdivisionSize Γ Γ')} {k : Fin 3} {l : Fin 4}
    (hk : (subdivisionVertex Γ Γ' parent rev t k).2 = subdivisionLevel rev l) :
    (l = 0 → t ∈ Set.range (subdivisionLowerFan Γ Γ')) ∧
      (l = 3 → t ∈ Set.range (subdivisionUpperFan Γ Γ')) := by
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  obtain ⟨hinj, hmids⟩ := subdivisionLevel_ne (rev := rev)
  rw [subdivisionVertex_cell] at hk
  rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a
  · refine ⟨fun _ => ⟨(a, j), rfl⟩, fun hl => ?_⟩
    subst hl
    fin_cases k <;> fin_cases j <;>
      simp [rimTail, rimHead, cellFan, fanApex, hinj.eq_iff, (hmids 3).1.symm] at hk
  · refine ⟨fun hl => ?_, fun _ => ⟨(a, j), rfl⟩⟩
    subst hl
    fin_cases k <;> fin_cases j <;>
      simp [rimTail, rimHead, cellFan, fanApex, hinj.eq_iff, (hmids 0).2.2.symm] at hk
  · constructor <;> rintro rfl <;> fin_cases k <;> fin_cases j <;>
      simp [rimTail, rimHead, cellFan, fanApex, hinj.eq_iff, (hmids 0).2.1.symm,
        (hmids 3).2.1.symm] at hk
  · constructor <;> rintro rfl <;> fin_cases k <;>
      simp [rimTail, rimHead, cellFan, fanApex, hinj.eq_iff, (hmids 0).2.1.symm,
        (hmids 3).2.1.symm] at hk

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

/-- The foam without decorations that underlies the straight foams of a subdivision. -/
noncomputable def straightFoam (rev : Bool) : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := subdivisionSize Γ Γ'
  vertex := subdivisionVertex Γ Γ' parent rev
  prev := rightHandNext (subdivisionVertex Γ Γ' parent rev)
  vertex_injective := subdivisionVertex_injective
  triangle_injective := h.straight_triangle_injective
  sides_le := sides_le_of_edgeShape h.edgeShape
  regular_opposite := regular_opposite_of_edgeShape h.edgeShape
  prev_of_not_binding _ := rightHandNext_of_not_binding
  prev_of_binding := next_of_binding_of_edgeShape subdivisionVertex_injective h.edgeShape
  exists_thick := exists_thick_of_edgeShape subdivisionVertex_injective h.edgeShape
  thickness := Quot.lift (subdivisionLabel Γ Γ') (label_eq_of_edgeShape h.edgeShape)
  thickness_pos f := by
    induction f using Quot.ind with
    | _ t => exact subdivisionLabel_pos t
  flow s hs := (thick_of_edgeShape subdivisionVertex_injective h.edgeShape s hs).1
  link _ hv := (h.straight_laws hv).1
  compatible _ hv := (h.straight_laws hv).2

/-- A straight foam lies in space as drawn. -/
theorem straightFoam_isEmbedded (rev : Bool) : (h.straightFoam rev).IsEmbedded id :=
  ⟨Function.injective_id.injOn, straight_affineIndependent, h.straight_inter,
    fun s hs => (thick_of_edgeShape subdivisionVertex_injective h.edgeShape s hs).2⟩

/-- The straight foam from a web to its subdivision, with decorations one. -/
noncomputable def downFoam : FoamBetween Γ Γ' where
  toFoam := h.straightFoam false
  decoration _ := 1
  embedded := h.straightFoam_isEmbedded false
  mem_slab := subdivision_mem_slab (Γ := Γ) (Γ' := Γ') (parent := parent) (rev := false)
  lower_collar := ⟨1 / 3, by norm_num, subdivisionLowerFan Γ Γ', fun e j => ⟨by
      show subdivisionLabel Γ Γ' (subdivisionCell Γ Γ' _) = _
      simp [subdivisionLabel], 0, fun k => by
      show subdivisionVertex Γ Γ' parent false (subdivisionLowerFan Γ Γ' (e, j)) (k + 0) = _
      rw [subdivisionLowerFan, subdivisionVertex_lower, add_zero]
      norm_num [fanStart, fanFinish, subdivisionLevel]⟩,
    fun t k hk => (exists_fan_of_level (rev := false) (l := 0) (k := k) (hk.trans
      (by norm_num [subdivisionLevel]))).1 rfl⟩
  upper_collar := ⟨1 / 3, by norm_num, subdivisionUpperFan Γ Γ', fun e j => ⟨by
      show subdivisionLabel Γ Γ' (subdivisionCell Γ Γ' _) = _
      simp [subdivisionLabel], 0, fun k => by
      show subdivisionVertex Γ Γ' parent false (subdivisionUpperFan Γ Γ' (e, j)) (k + 0) = _
      rw [subdivisionUpperFan, subdivisionVertex_upper, add_zero]
      norm_num [fanStart, fanFinish, subdivisionLevel]⟩,
    fun t k hk => (exists_fan_of_level (rev := false) (l := 3) (k := k) (hk.trans
      (by norm_num [subdivisionLevel]))).2 rfl⟩
  boundary_mem_planes := boundary_of_edgeShape h.edgeShape

/-- The straight foam from a subdivision back to the web, with decorations one. -/
noncomputable def upFoam : FoamBetween Γ' Γ where
  toFoam := h.straightFoam true
  decoration _ := 1
  embedded := h.straightFoam_isEmbedded true
  mem_slab := subdivision_mem_slab (Γ := Γ) (Γ' := Γ') (parent := parent) (rev := true)
  lower_collar := ⟨1 / 3, by norm_num, subdivisionUpperFan Γ Γ', fun e j => ⟨by
      show subdivisionLabel Γ Γ' (subdivisionCell Γ Γ' _) = _
      simp [subdivisionLabel], 0, fun k => by
      show subdivisionVertex Γ Γ' parent true (subdivisionUpperFan Γ Γ' (e, j)) (k + 0) = _
      rw [subdivisionUpperFan, subdivisionVertex_upper, add_zero]
      norm_num [fanStart, fanFinish, subdivisionLevel]⟩,
    fun t k hk => (exists_fan_of_level (rev := true) (l := 3) (k := k) (hk.trans
      (by norm_num [subdivisionLevel]))).2 rfl⟩
  upper_collar := ⟨1 / 3, by norm_num, subdivisionLowerFan Γ Γ', fun e j => ⟨by
      show subdivisionLabel Γ Γ' (subdivisionCell Γ Γ' _) = _
      simp [subdivisionLabel], 0, fun k => by
      show subdivisionVertex Γ Γ' parent true (subdivisionLowerFan Γ Γ' (e, j)) (k + 0) = _
      rw [subdivisionLowerFan, subdivisionVertex_lower, add_zero]
      norm_num [fanStart, fanFinish, subdivisionLevel]⟩,
    fun t k hk => (exists_fan_of_level (rev := true) (l := 0) (k := k) (hk.trans
      (by norm_num [subdivisionLevel]))).1 rfl⟩
  boundary_mem_planes := boundary_of_edgeShape h.edgeShape

end IsSubdivision

end GlFoam
