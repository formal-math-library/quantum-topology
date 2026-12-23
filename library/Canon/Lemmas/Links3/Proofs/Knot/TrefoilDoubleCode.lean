import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TrefoilDouble.Drawing

/-!
# The code of the double of the trefoil

A proof about Rasmussen's invariant uses a planar diagram code with sixteen crossings,
`Knot.TrefoilDouble.code`, with a direction.  The knots with this oriented code are the official
Whitehead doubles of the right-handed trefoil with two right-handed full twists and a positive
clasp.

## Main results

* `Published3.Links.TrefoilDouble.isDiagramOfSphere_code_iff`
-/

open scoped Manifold

namespace Published3.Links.TrefoilDouble

open Knot Knot.TrefoilDouble

/-- **The code of the double of the trefoil.** The code with its direction is a diagram of a knot of
the 3-sphere if and only if the knot is the twice twisted Whitehead double with positive clasp of
the right-handed trefoil. -/
theorem isDiagramOfSphere_code_iff (h : Int.gcd 2 3 = 1)
    (D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    code.IsDiagramOfSphere direction D ↔
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D := by
  refine ⟨fun hD => ?_, isDiagramOfSphere_code h⟩
  obtain ⟨T, hT, ho⟩ := TorusKnotTube.exists_isZeroFramed_preservesOrientation 2 3 h
  obtain ⟨D₀, hD₀⟩ := exists_tube_isWhiteheadDouble T hT ho
  obtain ⟨L, hL, hc⟩ := hD
  obtain ⟨L₀, hL₀, hc₀⟩ := isDiagramOfSphere_code h hD₀
  obtain ⟨T', h₁, h₂, D', h₃, h₄⟩ := hD₀
  exact ⟨T', h₁, h₂, D', h₃, (hL.trans ((Link.equivalent_iff_isotopic_of_one.1
    (hc.equivalent hc₀)).toSphere)).trans (hL₀.symm.trans h₄)⟩

end Published3.Links.TrefoilDouble
