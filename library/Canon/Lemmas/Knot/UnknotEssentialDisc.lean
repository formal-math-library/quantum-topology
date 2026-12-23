/-
The exterior of a knot isotopic to the unknot contains an essential disc.
-/
import Canon.Lemmas.Knot.UnknotSpanningDisc
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Knot.TubeExteriorMap

/-!
# Essential discs in the exterior of an unknotted knot

The spanning disc of the great circle of the 3-sphere is an essential disc of the exterior of the
standard tube (`Knot.SphereTube.isEssentialDisc_spanningDisc`).  Two tubes of one knot have
homeomorphic exteriors, and an isotopy of knots extends to a diffeomorphism of the sphere, which
carries tubes to tubes and exteriors to exteriors.  Essential discs are carried along
homeomorphisms.  Hence:

* `Knot.Tube.exists_isEssentialDisc_exterior_unknot`: the exterior of every tube around the
  unknot of the 3-sphere has an essential disc;
* `Knot.Tube.exists_isEssentialDisc_exterior_of_isotopic_unknot`: so has the exterior of every
  tube around a knot of the 3-sphere that is isotopic to the unknot.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Knot.Tube

/-- The exterior of every tube around the unknot of the 3-sphere has an essential disc. -/
theorem exists_isEssentialDisc_exterior_unknot (N : Tube Knot.unknot.toSphere) :
    ∃ D : Set N.exterior, Manifold3.IsEssentialDisc D := by
  have h0 : ∃ (N₀ : Tube Knot.unknot.toSphere) (D₀ : Set N₀.exterior),
      Manifold3.IsEssentialDisc D₀ := by
    rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    exact ⟨Knot.SphereTube.tube 0, _, Knot.SphereTube.isEssentialDisc_spanningDisc⟩
  obtain ⟨N₀, D₀, hD₀⟩ := h0
  obtain ⟨e⟩ := N₀.nonempty_homeomorph_exterior N
  exact ⟨e '' D₀, (Manifold3.isEssentialDisc_image_iff e).2 hD₀⟩

/-- The exterior of every tube around a knot of the 3-sphere that is isotopic to the unknot has
an essential disc. -/
theorem exists_isEssentialDisc_exterior_of_isotopic_unknot
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Tube K)
    (h : K.IsotopicB Knot.unknot.toSphere) :
    ∃ D : Set N.exterior, Manifold3.IsEssentialDisc D := by
  obtain ⟨Φ, hΦ⟩ := h.exists_mapDiffeo_sphere
  obtain ⟨e⟩ := N.nonempty_homeomorph_exterior_mapDiffeo Φ
  have key : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      L = Knot.unknot.toSphere → ∀ T : Tube L,
        ∃ D : Set T.exterior, Manifold3.IsEssentialDisc D := by
    intro L hL T
    subst hL
    exact T.exists_isEssentialDisc_exterior_unknot
  obtain ⟨D, hD⟩ := key _ hΦ (N.mapDiffeo Φ)
  exact ⟨e.symm '' D, (Manifold3.isEssentialDisc_image_iff e.symm).2 hD⟩

end Knot.Tube
