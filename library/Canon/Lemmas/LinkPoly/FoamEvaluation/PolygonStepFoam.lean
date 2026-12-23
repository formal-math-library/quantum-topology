/-
The foam of a polygon step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FacetDecoration
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEmbedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepLink
import Canon.LinkPoly.FoamEvaluation.Slab

/-!
# Polygon step foams

Two webs that differ by a flow `m` round a convex polygon are joined by the foam made of walls
over both and a membrane of thickness `m` in the middle plane, whose facet carries any decoration.

* `GlFoam.FoamBetween.polygonStep`: this foam.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

namespace IsPolygonStep

variable (h : IsPolygonStep Γ Γ' m P C)

/-- The foam without decorations of a polygon step. -/
noncomputable def foam : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := polygonSize Γ Γ' n
  vertex := polygonVertex Γ Γ' P C
  prev := rightHandNext (polygonVertex Γ Γ' P C)
  vertex_injective := h.toFlowStep.vertex_injective
  triangle_injective := h.toFlowStep.triangle_injective
  sides_le := sides_le_of_edgeShape h.toFlowStep.edgeShape
  regular_opposite := regular_opposite_of_edgeShape h.toFlowStep.edgeShape
  prev_of_not_binding _ hs := rightHandNext_of_not_binding hs
  prev_of_binding :=
    next_of_binding_of_edgeShape h.toFlowStep.vertex_injective h.toFlowStep.edgeShape
  exists_thick := exists_thick_of_edgeShape h.toFlowStep.vertex_injective h.toFlowStep.edgeShape
  thickness := Quot.lift (polygonLabel Γ Γ' n m) (label_eq_of_edgeShape h.toFlowStep.edgeShape)
  thickness_pos f := by
    induction f using Quot.ind with
    | _ t => exact h.toFlowStep.label_pos t
  flow s hs := (thick_of_edgeShape h.toFlowStep.vertex_injective h.toFlowStep.edgeShape s hs).1
  link := h.link h.toFlowStep.isRightHanded
  compatible := h.compatible h.toFlowStep.isRightHanded

/-- The facet of the membrane. -/
noncomputable def membraneFacet : Facet h.foam.vertex :=
  h.foam.facet (polygonMembrane Γ Γ' (0 : Fin n))

/-- The membrane is as thick as the flow of the step. -/
theorem thickness_membraneFacet : h.foam.thickness h.membraneFacet = m :=
  polygonLabel_membrane 0

/-- A polygon step lies in space as drawn. -/
theorem foam_isEmbedded : h.foam.IsEmbedded id :=
  ⟨polygon_injOn, h.affineIndependent, h.inter,
    fun s hs => (thick_of_edgeShape h.toFlowStep.vertex_injective h.toFlowStep.edgeShape s hs).2⟩

end IsPolygonStep

/-- The foam from `Γ` to a web with a flow `m` more round the polygon `P`: walls over both and
between them, in the middle plane, a membrane of thickness `m` with the decoration `D`. -/
noncomputable def FoamBetween.polygonStep (h : IsPolygonStep Γ Γ' m P C)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) : FoamBetween Γ Γ' where
  toFoam := h.foam
  decoration := (h.foam.facetDecoration h.thickness_membraneFacet D).decoration
  embedded := h.foam_isEmbedded
  mem_slab := polygon_mem_slab
  lower_collar := polygon_lower_collar
  upper_collar := polygon_upper_collar
  boundary_mem_planes := boundary_of_edgeShape h.toFlowStep.edgeShape

end GlFoam
