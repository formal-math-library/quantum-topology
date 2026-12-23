/-
The figure-eight code as a diagram of the mirror image of a trivial knot.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# The kinked circle

The mirror image of a trivial knot of the 3-sphere is trivial.  Its diagram with one positive curl
has the code `Diagram.Example.kinkCode true`, of writhe one.

## Main results

* `Kirby.ExoticTrace.exists_isDiagramOfSphere_kinkCode`: the diagram of writhe one.
-/

open scoped Manifold ContDiff

namespace Kirby.ExoticTrace

open Diagram

/-- The code with one positive curl is, with some direction, a diagram of writhe one of the mirror
image of every trivial knot of the 3-sphere. -/
theorem exists_isDiagramOfSphere_kinkCode
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L.IsotopicB Knot.unknot.toSphere) :
    ∃ o : (Example.kinkCode true).Orientation,
      (Example.kinkCode true).IsDiagramOfSphere o L.sphereMirror ∧
        (Example.kinkCode true).writhe o = 1 := by
  refine ⟨Example.kinkCodeOrientation true, ⟨Knot.unknot, ?_, Example.kinkPlane,
    Sliced.presents_kinkCode_kinkPlane,
    Example.kinkPlane.isDiagramOf_unknot_of_crossingNumber_le_two ?_⟩, Example.writhe_kinkCode.1⟩
  · have h := LinkPoly.MortonCromwell.isotopic_sphereMirror hL
    rwa [← LinkPoly.MortonCromwell.toSphere_mirror, Knot.mirror_unknot_eq] at h
  · rw [Example.kinkPlane_crossingNumber]
    norm_num

end Kirby.ExoticTrace
