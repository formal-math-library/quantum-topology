/-
Diagrams of mirror images of links in the sphere.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# Diagrams of mirror images in the sphere

The mirror image in space goes to the mirror image in the sphere, so a diagram with all crossings
switched is a diagram of the mirror image of the link.

## Main results

* `LinkPoly.MortonCromwell.isDiagramOfSphere_mirror`: the mirror code of a diagram is a diagram
  of the mirror image.
-/

open scoped Manifold ContDiff

namespace LinkPoly.MortonCromwell

open Diagram

/-- The mirror code of a diagram is a diagram of the mirror image. -/
theorem isDiagramOfSphere_mirror {k : ℕ} {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) :
    P.mirror.IsDiagramOfSphere ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ K.sphereMirror := by
  obtain ⟨L, hKL, hL⟩ := h
  refine ⟨L.mirror, ?_, hL.mirror⟩
  rw [toSphere_mirror]
  exact isotopic_sphereMirror hKL

end LinkPoly.MortonCromwell
