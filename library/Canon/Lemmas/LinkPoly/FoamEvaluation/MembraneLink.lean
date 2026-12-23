/-
The links of the vertices of a membrane triangulation.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneLaws
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepLink

/-!
# Links in a membrane

A square step is a step of one unit round a convex polygon with four corners, and the membrane
triangulation is that of this step.

* `GlFoam.IsSquareStep.isPolygonStep`: square steps are polygon steps.
* `GlFoam.membrane_link`: every vertex has the link of a point of a foam.
* `GlFoam.membrane_compatible`: the cyclic orders around every vertex are compatible.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- A square step is a polygon step of thickness one about the centre of the quadrilateral. -/
theorem IsSquareStep.isPolygonStep (h : IsSquareStep Γ Γ' P) :
    IsPolygonStep Γ Γ' 1 P (quadCentre P) := by
  classical
  have key : ∀ j, det2 (P j - quadCentre P) (P (j + 1) - quadCentre P) =
      (det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1)) +
        det2 (P (j + 3 + 1) - P (j + 3)) (P (j + 3 + 2) - P (j + 3 + 1))) / 4 := by
    intro j
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp [det2, quadCentre]; ring
  have hside : ∀ j k : Fin 4, det2 (P (j + 1) - P j) (P k - P j) = 0 ∨
      det2 (P (j + 1) - P j) (P k - P j) = det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1)) ∨
      det2 (P (j + 1) - P j) (P k - P j) =
        det2 (P (j + 3 + 1) - P (j + 3)) (P (j + 3 + 2) - P (j + 3 + 1)) := by
    intro j k
    obtain rfl | rfl | rfl | rfl : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
    · exact Or.inl (by simp [det2])
    · exact Or.inl (by simp [det2]; ring)
    · exact Or.inr (Or.inl (by simp [det2]; ring))
    · rw [show j + 3 + 1 = j by omega, show j + 3 + 2 = j + 1 by omega]
      exact Or.inr (Or.inr (by simp [det2]; ring))
  refine ⟨zero_lt_one, ?_, fun p q => ?_, fun x y => (h.meet x y).imp_left ?_, h.quad, h.valence⟩
  · rcases h.convex with hc | hc
    · refine ⟨1, fun j => ?_, fun j k => ?_, h.corner_injective⟩
      · linarith [key j, hc j, hc (j + 3)]
      · rcases hside j k with e | e | e <;> rw [e] <;> linarith [hc j, hc (j + 3)]
    · refine ⟨-1, fun j => ?_, fun j k => ?_, h.corner_injective⟩
      · linarith [key j, hc j, hc (j + 3)]
      · rcases hside j k with e | e | e <;> rw [e] <;> linarith [hc j, hc (j + 3)]
  · rw [h.step p q]
    push_cast
    ring
  · rintro ⟨e1, e2⟩
    rw [e1, e2]

/-- A membrane triangulation follows the right-hand rule. -/
theorem membrane_isRightHanded (h : IsSquareStep Γ Γ' P) :
    IsRightHanded (polygonVertex Γ Γ' P (quadCentre P))
      (rightHandNext (polygonVertex Γ Γ' P (quadCentre P))) :=
  ⟨membraneVertex_injective h, membrane_next_of_binding h, membrane_exists_thick h,
    membrane_rightHandOrder h⟩

/-- Every vertex of a membrane triangulation has the link of a point of a foam. -/
theorem membrane_link (h : IsSquareStep Γ Γ' P) : ∀ v ∈ points (membraneVertex Γ Γ' P),
    IsInteriorLink (linkGraph (membraneVertex Γ Γ' P) v) ∨
      IsBoundaryLink (linkGraph (membraneVertex Γ Γ' P) v) :=
  h.isPolygonStep.link (membrane_isRightHanded h)

/-- The cyclic orders around every vertex of a membrane triangulation are compatible. -/
theorem membrane_compatible (h : IsSquareStep Γ Γ' P) : ∀ v ∈ points (membraneVertex Γ Γ' P),
    IsCompatibleAt (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) v :=
  h.isPolygonStep.compatible (membrane_isRightHanded h)

end GlFoam
