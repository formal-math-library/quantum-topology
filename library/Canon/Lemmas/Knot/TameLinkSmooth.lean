/-
A tame link of the 3-sphere is ambient isotopic, orientations included, to a smooth link.
-/
import Canon.Knot.TameLink
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Knot.PolygonalLinkRounding

/-!
# Tame links are ambient isotopic to smooth links

* `Knot.IsTameLink.exists_link_orientedLinkAmbientIsotopic`: a tame link of the 3-sphere, given
  by closed curves, is ambient isotopic as an oriented link to a smooth link.  The polygonal link
  to which it is ambient isotopic is rounded at its corners
  (`Knot.IsPolygonalLink.exists_link_ambientIsotopic`), and the components of the smooth link so
  obtained are directed as the given curves (`Knot.exists_reorient_orientedLinkAmbientIsotopic`).
-/

open scoped Manifold

namespace Knot

/-- A tame link of the 3-sphere with `l` components, given by closed curves of period `2π`, is
ambient isotopic as an oriented link to a smooth link with `l` components. -/
theorem IsTameLink.exists_link_orientedLinkAmbientIsotopic {l : ℕ}
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hL : IsTameLink L) :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      OrientedLinkAmbientIsotopic K.toFun L := by
  obtain ⟨hc, hp, hi, P, hP, hiso⟩ := hL
  obtain ⟨K₀, hK₀⟩ := hP.exists_link_ambientIsotopic
  obtain ⟨ε, h⟩ :=
    exists_reorient_orientedLinkAmbientIsotopic hc hp hi K₀.toSphere (hiso.trans hK₀)
  exact ⟨_, h⟩

end Knot
