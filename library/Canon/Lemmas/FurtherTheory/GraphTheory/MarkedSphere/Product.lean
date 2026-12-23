/-
The product of a marked sphere with the circle.
-/
import Canon.Lemmas.FurtherTheory.GraphTheory.CircleProduct
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Loops

/-!
# The product of a marked sphere with the circle

The two bent cylinders over a sphere with marked points, with their vertical ribbons, glue to
`S² × S¹` with the circles over the marked points.

## Main definitions and results

* `FurtherTheory.GraphTheory.MarkedSphere.isGluing_circles`: the gluing.
* `FurtherTheory.GraphTheory.MarkedSphere.graph`: the graph drawn by three loops around the round
  circle.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory CGP CGP.Keychain DGGPR DecoratedCobordism Set
open RibbonGraphB

noncomputable section

universe v u

namespace FurtherTheory.GraphTheory.MarkedSphere

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P : Set (DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2))} {hP : P.Finite}
  {hpt : InjOn DGGPR.MarkedPoint.pt P} {n : ℕ} (D : MarkTubes (markedSphere P hP hpt) n)

/-- The points of a graph of the closed bordism `S² × S¹` that consists of the circles. -/
theorem support_eq_of_figure_eq
    {G : DGGPR.CobordismGraph (S := (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C))
      (S' := (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C)) closedBordism}
    (hf : G.figure = (circlesFigure P univ, ∅)) : G.support = circlesSupport P := by
  have h := G.iUnion_chart_image_support_eq
  rw [hf] at h
  simp only [mem_empty_iff_false, iUnion_false, iUnion_empty, union_empty] at h
  have h' := h.trans (fst_image_circlesFigure P)
  refine Set.ext fun y => ⟨?_, fun hy => Or.inl (Or.inl (h'.ge hy))⟩
  rintro ((hy | ⟨_, ⟨p, hp, -⟩, -⟩) | ⟨_, ⟨p, hp, -⟩, -⟩)
  exacts [h'.le hy, hp.elim, hp.elim]

/-- The two bent cylinders over a marked sphere glue to `S² × S¹` with the circles over the marked
points. -/
theorem isGluing_circles (a b : ℤ)
    {G : DGGPR.CobordismGraph (S := (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C))
      (S' := (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C)) closedBordism}
    (hf : G.figure = (circlesFigure P univ, ∅)) :
    (Bent.inCob D a).IsGluing ((Bent.outCob D b).relabelIn
      (SurfaceIso.sumComm (markedSphere P hP hpt) (opposite (markedSphere P hP hpt))))
      ⟨closedBordism, G, a + b⟩ := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨B, hB, -⟩ := ((markedSphere P hP hpt).sum (opposite (markedSphere P hP hpt))).isLagrangian
  have e₁ : (Bent.inCob D a).graph.support =
      {w | CGP.cylinderProj (ClosedOrientedManifold.sphere 2) w ∈ DGGPR.MarkedPoint.pt '' P} :=
    Set.ext fun w => (Set.ext_iff.1 (Bent.support_inGraph D) w).trans (mem_support_model D w)
  have e₂ : ((Bent.outCob D b).relabelIn (SurfaceIso.sumComm (markedSphere P hP hpt)
      (opposite (markedSphere P hP hpt)))).graph.support =
      {w | CGP.cylinderProj (ClosedOrientedManifold.sphere 2) w ∈ DGGPR.MarkedPoint.pt '' P} :=
    Set.ext fun w => (Set.ext_iff.1 ((CobordismGraph.support_relabelIn _ _).trans
      (Bent.support_outGraph D)) w).trans (mem_support_model D w)
  refine ⟨halfMap β 0, halfMap β 1, isGluing_halfMap hβ, ?_, ?_, ?_, B, hB, ?_⟩
  · rw [e₁, e₂]
    exact (support_eq_of_figure_eq hf).trans (image_halfMap_union P hβ).symm
  · refine (congrArg (fun F : BordismFigure C Space => {z ∈ F.1 | z.1 ∉
      range (halfMap β 0 ∘ (cylinder (ClosedOrientedManifold.sphere 2)).bendIn.outEnd)}) hf).trans
      ((circlesFigure_off_seam P hβ).trans ?_)
    rw [← map_halfMap_verticalFigure P hP hpt hβ 0, ← map_halfMap_verticalFigure P hP hpt hβ 1]
    exact (congrArg₂ (fun F F' : BordismFigure C
        (cylinder (ClosedOrientedManifold.sphere 2)).carrier =>
      (F.map (halfMap β 0)).1 ∪ (F'.map (halfMap β 1)).1)
      (Bent.figure_inGraph D) (Bent.figure_outGraph D)).symm
  · refine (congrArg Prod.snd hf).trans (union_empty_iff.2
      ⟨image_eq_empty.2 ?_, image_eq_empty.2 ?_⟩).symm
    · exact congrArg Prod.snd (Bent.figure_inGraph D)
    · exact congrArg Prod.snd (Bent.figure_outGraph D)
  · exact ((congrArg (a + b - ·) (maslovIndexB_prodCircle hB _ _ _)).trans (sub_zero _)).symm

/-- The graph of the closed bordism `S² × S¹` drawn by three loops around the round circle. -/
def graph (A : Fin 3 → C) :
    DGGPR.CobordismGraph (S := (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C))
      (S' := (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C)) closedBordism where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := (drawing A).diagram
  nhd := (drawing A).nhd
  chart _ := (drawing A).chart
  isOpen_nhd := (drawing A).isOpen_nhd
  support_subset_nhd := inter_subset_left.trans (drawing A).support_subset_nhd
  contMDiffOn_chart _ := (drawing A).contMDiffOn_chart
  injOn_chart _ := (drawing A).injOn_chart
  preservesAt_chart _ := (drawing A).preservesAt_chart
  bottom_end _ ha := ha.elim
  marks_bottom _ hp := hp.elim
  top_end _ ha := ha.elim
  marks_top _ hp := hp.elim

/-- The graph has the figure of the drawing. -/
theorem figure_graph (A : Fin 3 → C) : (graph A).figure = (drawing A).graph.figure := by
  have hc : (drawing A).diagram.support ⊆ openCube := fun _ hy =>
    (mem_openCube_or_face _ hy).resolve_right fun ⟨top, a, ha, _⟩ => by cases top <;> exact ha
  have h := (drawing A).diagram.support_eq_figure
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
  · obtain ⟨-, w, hw, -, rfl⟩ := ((graph A).mem_figure_fst_iff z).1 hz
    exact ⟨w, hw, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    have hs : w.1 ∈ (drawing A).diagram.support := h.superset (Or.inl ⟨w, hw, rfl⟩)
    exact ((graph A).mem_figure_fst_iff _).2
      ⟨⟨_, (drawing A).support_subset_nhd hs⟩, w, hw, hc hs, rfl⟩
  · obtain ⟨-, _, ⟨c, -⟩, -⟩ := ((graph A).mem_figure_snd_iff z).1 hz
    exact c.elim0
  · obtain ⟨_, ⟨c, -⟩, -⟩ := hz
    exact c.elim0

end FurtherTheory.GraphTheory.MarkedSphere

end
