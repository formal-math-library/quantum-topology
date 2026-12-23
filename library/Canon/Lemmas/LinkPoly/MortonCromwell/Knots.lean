import Canon.Knot.ConwayKnot
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# The two knots exist

The two codes with eleven crossings are diagrams of knots in the 3-sphere.

## Main results

* `LinkPoly.MortonCromwell.exists_conwayKnot_kinoshitaTerasakaKnot`
-/

open scoped Manifold

namespace LinkPoly.MortonCromwell

open Diagram Knot

/-- There are a Conway knot and a Kinoshita–Terasaka knot. -/
theorem exists_conwayKnot_kinoshitaTerasakaKnot :
    ∃ C KT : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsConwayKnot C ∧ IsKinoshitaTerasakaKnot KT := by
  let oC : conwayKnotDiagram.Orientation :=
    ⟨fun d => decide (d.2 = 2 ∨ d.2 = (![3, 1, 3, 3, 3, 1, 1, 1, 3, 1, 3] : Fin 11 → ZMod 4) d.1),
      by decide +kernel, by decide +kernel, fun k => k.elim0⟩
  let oKT : kinoshitaTerasakaDiagram.Orientation :=
    ⟨fun d => decide (d.2 = 2 ∨ d.2 = (![1, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3] : Fin 11 → ZMod 4) d.1),
      by decide +kernel, by decide +kernel, fun k => k.elim0⟩
  obtain ⟨k, L, hL⟩ := PD.exists_isDiagramOf conwayKnotDiagram oC
  obtain ⟨k', L', hL'⟩ := PD.exists_isDiagramOf kinoshitaTerasakaDiagram oKT
  obtain rfl : k = 1 := hL.numComponents_eq.symm.trans (by decide +kernel)
  obtain rfl : k' = 1 := hL'.numComponents_eq.symm.trans (by decide +kernel)
  exact ⟨L.toSphere, L'.toSphere, ⟨oC, hL.toSphere⟩, ⟨oKT, hL'.toSphere⟩⟩

end LinkPoly.MortonCromwell
