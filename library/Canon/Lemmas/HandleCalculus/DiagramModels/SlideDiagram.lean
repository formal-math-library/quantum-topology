/-
The diagrams before and after a handle slide in genus two.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideSmooth
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideSplitting
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Trisection.DiagramCurves

/-!
# The diagrams of a handle slide in genus two

* `HandleCalculus.DiagramModels.slideDiagram`, `HandleCalculus.DiagramModels.slidDiagram`: the
  diagrams `(2; 2, 2, 2)` before and after the slide.
-/

open Set Surface Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- Curves of different colours that never meet form a diagram once they are embedded and every
pair of colours is a Heegaard diagram. -/
def slideDiagramOf (γ : Fin 3 → Fin 2 → Circle → standard 2) (h : γ = slideCurve ∨ γ = slidCurve) :
    Trisection.Diagram :=
  .ofCurves { carrier := standard 2, orientation := standardOrientation 2 } (k := fun _ => 2)
    { isSmoothEmbedding := isSmoothEmbedding_slide h
      transverse := fun c c' hc i j s t e =>
        (disjoint_left.1 (disjoint_slide (i := i) (i' := j) h (.inl hc)) ⟨_, rfl⟩ ⟨_, e.symm⟩).elim
      noTriple := fun i j _ => by
        rw [(disjoint_slide (i := i) (i' := j) h (Or.inl (by decide : (0 : Fin 3) ≠ 1))).inter_eq]
        exact empty_disjoint _
      heegaard := exists_isHeegaardDiagram_slide γ h }

/-- The diagram before the slide. -/
def slideDiagram : Trisection.Diagram := slideDiagramOf slideCurve (Or.inl rfl)

/-- The diagram after the slide. -/
def slidDiagram : Trisection.Diagram := slideDiagramOf slidCurve (Or.inr rfl)

end HandleCalculus.DiagramModels
