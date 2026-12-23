/-
A skein triple in a ball of the 3-sphere is a skein triple of diagrams.
-/
import Canon.Diagram.LinkSkein
import Canon.Lemmas.Knot.SkeinTriple.Diagram
import Canon.Lemmas.Knot.SkeinTripleSphere

/-!
# A skein triple in a ball of the 3-sphere is a skein triple of diagrams

Three oriented links of the 3-sphere which form a skein triple in a coordinate ball
(`Knot.IsSkeinTriple`) have diagrams which differ at one crossing only, where they show a
positive crossing, a negative crossing and the oriented smoothing (`Diagram.IsLinkSkeinTriple`):
a stereographic projection from a point off the three links and off the ball carries the triple
to a skein triple in a ball of `ℝ³`, which is a skein triple of diagrams.

## Main results

* `Knot.IsSkeinTriple.isLinkSkeinTriple`: the statement.
-/

open scoped Manifold ContDiff

open Diagram

namespace Knot

/-- **A skein triple in a ball of the 3-sphere is a skein triple of oriented links in the sense
of diagrams.** -/
theorem IsSkeinTriple.isLinkSkeinTriple {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    Diagram.IsLinkSkeinTriple Kp Km K0 := by
  obtain ⟨Lp, Lm, L0, hT, hp, hm, h0⟩ := h.exists_toSphere
  obtain ⟨P, M, Z, hPMZ, hP, hM, hZ⟩ := hT.exists_isSkeinTriple_diagram
  exact ⟨P, M, Z, hPMZ, hP.toSphere.of_isotopic hp.symm, hM.toSphere.of_isotopic hm.symm,
    hZ.toSphere.of_isotopic h0.symm⟩

end Knot
