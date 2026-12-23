/-
Surgery presentations with a chosen identification, and the manifolds that have one.
-/
import Canon.Export.CGP.SpherePresentation
import Canon.Lemmas.Checks.Proofs.IntegralDehnSurgery
import Canon.Published2.FramedSurgery

/-!
# Surgery presentations with an identification

`Export.SurgeryPresentation` is a framed link in the 3-sphere together with an identification of the
result of the surgery with a given 3-manifold.  The manifolds for which there is one are those that
officially have a surgery presentation.

## Main statement

* `Published2.Links.FramedSurgery.hasSurgeryPresentation_iff_nonempty`
-/

open scoped Manifold ContDiff

namespace Published2.Links.FramedSurgery

/-- A 3-manifold has a surgery presentation if and only if some framed link in the 3-sphere is a
surgery presentation of it with a chosen identification. -/
theorem hasSurgeryPresentation_iff_nonempty {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} :
    Published2.FramedSurgery.HasSurgeryPresentation N o ↔
      Nonempty (Export.SurgeryPresentation o) := by
  constructor
  · rintro ⟨n, L, h⟩
    obtain ⟨T, hT, h⟩ := Checks.IntegralDehnSurgery.isSurgeryManifold_iff_exists.1 h
    obtain ⟨g, hg⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ T _ _ o).1 h
    exact ⟨n, L, g, T, hT, hg⟩
  · rintro ⟨n, L, g, T, hT, hg⟩
    exact ⟨n, L, Checks.IntegralDehnSurgery.isSurgeryManifold_iff_exists.2
      ⟨T, hT, hg.isOrientedDehnSurgery⟩⟩

end Published2.Links.FramedSurgery
