/-
Every morphism of linked balls is read in coordinates.
-/
import Canon.Lemmas.FloerLinks.Ball.Assembly
import Canon.Lemmas.FloerLinks.BallCoordinates.AnnulusChart
import Canon.Lemmas.FloerLinks.BallCoordinates.CobordismCoordinates
import Canon.Lemmas.FloerLinks.BallCoordinates.EndCharts
import Canon.Lemmas.FloerLinks.BallCoordinates.PointOffSurface
import Canon.Lemmas.FloerLinks.BallCoordinates.SphereCharts

/-!
# Coordinates exist

Every morphism of linked balls has product coordinates, positive at the bottom and off some
segment, and in all of them and every chart of the sphere it is a link cobordism.

## Main results

* `FloerLinks.Ball.hasCoordinates`: the morphisms are read in coordinates.
-/

open FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

/-- **Every morphism is read in all adapted coordinates.** -/
theorem hasCoordinates : HasCoordinates := fun X Y f =>
  ⟨exists_isAnnulusChart f, exists_isSphereChart, fun Θ hΘ => by
    obtain ⟨j, -, hj, hjb⟩ := exists_isBoundary_bottom hΘ
    refine ⟨⟨j, hj, hjb⟩, exists_point_off_surface hΘ, fun q τ hτ hq => ?_⟩
    obtain ⟨c, c', h1, h2, h3, h4⟩ := exists_endCharts hΘ hτ hq
    exact ⟨c, c', h1, h2, h3, h4, exists_isCobordismInCoordinates hΘ hτ hq h2 h4⟩⟩

end FloerLinks.Ball

end
