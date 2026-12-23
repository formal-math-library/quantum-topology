/-
The exterior of a tube of straight runs along a lattice polygon and the official exterior of its
knot.
-/
import Canon.Bridge.Proofs.Knot.Cable
import Canon.Other.Proofs.Lemmas.Knot.Tube.RunTubeExterior
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.PatternUnknot

/-!
# Exteriors of tubes of straight runs

`Canon.RunTube.exterior R`, used in the proofs about algorithms for knots, is the complement in the
3-sphere of a tube with square cross-section about a list `R` of straight runs between integer
points.  When the runs follow a closed lattice polygon, this is the official exterior
`Knot.Tube.exterior` of the knots of the type of the polygon, up to homeomorphism, for every
tubular neighbourhood.

## Main results

* `Published2.Links.Tube.nonempty_homeomorph_runTube_exterior`
-/

noncomputable section

open Set
open scoped Manifold

namespace Published2.Links.Tube

open Canon GridPoint GridExterior LatticePolygon

/-- The complement of the tube of axis-parallel runs along a closed lattice polygon, in the
sense of the proofs, is homeomorphic to the official exterior of every knot of the type of the
polygon, with respect to every tubular neighbourhood of the knot in the 3-sphere. -/
theorem nonempty_homeomorph_runTube_exterior {R : List RunTube.Run} {L : List (ℤ × ℤ × ℤ)}
    (hR : ∀ r ∈ R, RunTube.IsAxisParallel r) (hL : IsLatticePolygon L)
    (hbody : RunTube.body R = ⋃ k ∈ Finset.range L.length,
      segment ℝ (latticePoint (coord (point L k))) (latticePoint (coord (point L (k + 1)))))
    {K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.toPeriodOneKnot.type = Polygon.type _ hL.isEmbedded_polygon) (T : _root_.Knot.Tube K.toSphere) :
    Nonempty (T.exterior ≃ₜ RunTube.exterior R) := by
  obtain ⟨e⟩ := RunTube.nonempty_homeomorph_knotExterior hR hL hL.isEmbedded_polygon hbody
    K.toPeriodOneKnot hK T.isSmoothTube_solidTorus
    (T.tubeCore_solidTorus.trans (_root_.Knot.Link.sphereImage_toPeriodOne K).symm)
  exact ⟨(Homeomorph.setCongr T.knotExterior_solidTorus.symm).trans e⟩

end Published2.Links.Tube
