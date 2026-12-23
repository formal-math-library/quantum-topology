import Canon.Bridge.Proofs.CGP.PresentationDrawing
import Canon.Published2.RibbonPresentation

/-!
# The ribbon graph of a surgery presentation

The rest of a surgery presentation, its diagram without the annuli over the link, draws the ribbon
graph of the presentation in the 3-sphere, and the surgery map carries this drawing to the
presented ribbon graph of the manifold.

## Main results

* `Published2.Links.RibbonPresentation.isGraphPart_iff_figure_eq_rest`: the diagrams of the ribbon
  graph of a presentation are the diagrams with the figure of `CGP.IsSurgeryPresentation.rest`.
* `Published2.Links.RibbonPresentation.isSurgeryPresentation_iff_eq_drawing`: the ribbon graph of
  the manifold which is presented is the one drawn by `CGP.IsSurgeryPresentation.drawing`.
-/

open CategoryTheory Metric Published2.RibbonPresentation
open scoped Manifold ContDiff

namespace Published2.Links.RibbonPresentation

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- **The rest of a surgery presentation draws its ribbon graph**: for every surgery presentation,
a diagram draws the ribbon graph of the presentation if and only if it has the same figure as the
rest of the presentation. -/
theorem isGraphPart_iff_figure_eq_rest (h : CGP.IsSurgeryPresentation Tb φ Λ κ T)
    (Λ₀ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) :
    IsGraphPart Λ κ Λ₀ ↔ Λ₀.figure = h.rest.figure := by
  have e : h.rest.figure = ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) := by
    rw [CGP.IsSurgeryPresentation.rest, RibbonGraphB.Diagram.figure_withoutAnnuli]
    refine Prod.ext (Set.ext fun z => and_congr Iff.rfl ?_) rfl
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
  rw [IsGraphPart, e]

/-- **The drawing of a surgery presentation draws the presented ribbon graph**, and no other ribbon
graph has this surgery presentation. -/
theorem isSurgeryPresentation_iff_eq_drawing (h : CGP.IsSurgeryPresentation Tb φ Λ κ T)
    (T' : RibbonGraphB.InManifold C o) :
    CGP.IsSurgeryPresentation Tb φ Λ κ T' ↔ T' = h.drawing.graph := by
  rw [h.drawing_graph]
  refine ⟨fun h' => RibbonGraphB.InManifold.ext_figure (h'.2.2.2.trans h.2.2.2.symm), ?_⟩
  rintro rfl
  exact h

end Published2.Links.RibbonPresentation
