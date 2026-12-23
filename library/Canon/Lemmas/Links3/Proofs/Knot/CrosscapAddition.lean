/-
The model crosscap in a box at the edge of a spanning surface adds a crosscap to it.
-/
import Canon.Lemmas.Links3.Knot.CrosscapAddition
import Canon.Published3.Knot.CrosscapAddition

/-!
# The model crosscap adds a crosscap

For a box at the edge of a spanning surface `F` of a link, at the component `j`,
`Knot.GordonLitherland.EdgeBox.surface` is `F` with the model crosscap in the box.  It arises from
`F` by adding a crosscap at `j` in the sense of `Published3.IsCrosscapAddition`, and spans the link
whose component `j` runs along the crosscap in the box.

## Main statement

* `Published3.Links.CrosscapAddition.isCrosscapAddition_surface`
-/

namespace Published3.Links.CrosscapAddition

open Knot Knot.GordonLitherland Knot.GordonLitherland.Crosscap
open scoped Manifold ContDiff

/-- A spanning surface with the model crosscap in a box at the component `j` arises from the surface
by adding a crosscap at `j`. -/
theorem isCrosscapAddition_surface {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n} (hF : L.IsSpanningSurface F)
    (B : EdgeBox L F j) :
    IsCrosscapAddition j L F (B.arcLink kink isModelArc_kink) B.surface :=
  have ⟨φ, hφ, h₁, h₂, _, h₃⟩ := exists_chart_edgeBox B
  ⟨hF, B.isSpanningSurface_surface hF, B.isotopicB_arcLink_kink, φ, hφ, h₁, h₂, h₃⟩

end Published3.Links.CrosscapAddition
