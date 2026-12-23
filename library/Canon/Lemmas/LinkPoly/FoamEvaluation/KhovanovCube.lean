/-
Khovanov's complex of a link diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImage
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovSpace
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThinFacetsTwo
import Canon.LinkPoly.FoamEvaluation.Complex

/-!
# Khovanov's complex of a link diagram

The flattenings of a diagram are indexed by sets of crossings, and the basic cobordism runs from
the flattening of a set without one of its crossings to that of the set.

## Main definitions

* `GlFoam.DrawnDiagram.flattening`: the web `D_J` of a set `J` of crossings.
* `GlFoam.DrawnDiagram.basicFoam`: the basic cobordism.
-/

namespace GlFoam

open Triangulation

namespace DrawnDiagram

variable (D : DrawnDiagram)

open Classical in
/-- The resolutions of the flattening `D_J`: the `1`-flattening at the crossings in `J`, the
`0`-flattening at the others.  At a crossing of writhe `1` the `0`-flattening has the thick edge and
the `1`-flattening is the oriented one, at a crossing of writhe `-1` it is the other way round. -/
noncomputable def flatteningState (J : Finset (Fin D.numCrossings)) : D.State := fun c =>
  ⟨if c ∈ J ↔ D.IsPositive c then 0 else 1, by
    have := D.leftColour_pos c
    have := D.rightColour_pos c
    split_ifs <;> omega⟩

/-- The segments of a resolution of a diagram of colour one have thickness one or two. -/
theorem isGl_resolution (h : D.IsUncoloured) (r : D.State) : (D.resolution r).IsGl 2 := by
  intro i
  have key : ∀ x, D.pieceThickness r x ≤ 2 := by
    rintro (e | ⟨c, k⟩)
    · simp only [pieceThickness, Sum.elim_inl]
      split_ifs <;> simp [h e]
    · have hl : D.leftColour c = 1 := h _
      have hr : D.rightColour c = 1 := h _
      have hc := (r c).2
      have hs : D.rung r c ≤ 1 := by
        rw [rung]
        omega
      show ladderLabel (D.leftColour c) (D.rightColour c) (D.rung r c) k ≤ 2
      rw [hl, hr]
      fin_cases k <;> simp [ladderLabel] <;> omega
  exact key _

/-- The step from one flattening to the next. -/
theorem isStepAt_flatteningState {J : Finset (Fin D.numCrossings)} {b : Fin D.numCrossings}
    (hb : b ∈ J) : D.IsStepAt b (D.flatteningState (J.erase b)) (D.flatteningState J) := by
  classical
  refine ⟨fun d hd => Fin.ext (if_congr (by simp [hd]) rfl rfl), ?_⟩
  split_ifs with h <;> simp [flatteningState, h, hb]

/-- The facets of a step foam have thickness at most two. -/
theorem thickness_stepFoam_le (h : D.IsUncoloured) {c : Fin D.numCrossings} {r r' : D.State}
    (hs : D.IsStepAt c r r') (f) : (D.stepFoam hs).thickness f ≤ 2 := by
  have key : ∀ {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (hP : IsSquareStep Γ Γ' P), Γ.IsGl 2 →
      Γ'.IsGl 2 → ∀ f, (FoamBetween.membrane hP).thickness f ≤ 2 := by
    intro Γ Γ' P hP h₀ h₁ f
    induction f using Quot.ind with
    | _ t =>
      show membraneLabel Γ Γ' t ≤ 2
      induction t using Fin.addCases with
      | left t => exact (Fin.append_left _ _ t).trans_le (h₀ _)
      | right t =>
        rw [membraneLabel, Fin.append_right]
        induction t using Fin.addCases with
        | left t => exact (Fin.append_left _ _ t).trans_le (h₁ _)
        | right t => exact (Fin.append_right _ _ t).trans_le (by norm_num)
  revert f
  by_cases hp : D.IsPositive c
  · rw [stepFoam, dif_pos hp]
    exact key _ (D.isGl_resolution h _) (D.isGl_resolution h _)
  · rw [stepFoam, dif_neg hp]
    exact key _ (D.isGl_resolution h _) (D.isGl_resolution h _)

/-- The web `D_J` of Khovanov: at the crossings in `J` the diagram has the `1`-flattening, at the
others the `0`-flattening. -/
noncomputable abbrev flattening (h : D.IsUncoloured) (J : Finset (Fin D.numCrossings)) :
    KhovanovFoam.Web :=
  (D.resolution (D.flatteningState J)).thinWeb (D.isGl_resolution h _)

/-- The basic cobordism from the web `D_J` without the crossing `b` in `J` to `D_J`: the singular
saddle at this crossing. -/
noncomputable def basicFoam (h : D.IsUncoloured) {J : Finset (Fin D.numCrossings)}
    {b : Fin D.numCrossings} (hb : b ∈ J) :
    KhovanovFoam.Foam (D.flattening h (J.erase b)) (D.flattening h J) :=
  (D.stepFoam (D.isStepAt_flatteningState hb)).thinFoam
    ((D.stepFoam _).isThinLocal_of_thickness_le (D.thickness_stepFoam_le h _))
    (fun f => (D.thickness_stepFoam_le h _ f).trans (by norm_num)) _ _ 0

end DrawnDiagram

end GlFoam
