import Canon.Lemmas.Sutured.TorusFactor
import Canon.Sutured.KnotClosure.Models.PageClosure

/-!
# The closure of a knot that bounds no surface

## Main results

* `Supplements.exists_bareClosure`: a circle factor of the three-torus bounds no surface, and an
  annulus closes up its exterior and keeps the meridian.
-/

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- An annulus closes up the exterior of a knot so that the two edges of each meridional annulus go
to one curve. -/
theorem inclM_collar_bareClosure {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {oM : Manifold.Orientation (𝓡 3) M}
    (ho : T.PreservesOrientation oM) (h : ∀ F, ¬ Knot.IsSeifertSurface K F)
    (i : Fin (bareClosure ho h).sutures.numAnnuli) (z : Circle) :
    (bareClosure ho h).closure.inclM ((bareClosure ho h).sutures.collar i (z, 1)) =
      (bareClosure ho h).closure.inclM ((bareClosure ho h).sutures.collar i (z, -1)) := by
  refine ((inclT_edge i z ⟨1, by norm_num⟩).symm.trans ?_).trans (inclT_edge i z ⟨-1, by norm_num⟩)
  exact congrArg (gluing T).inr (Subtype.ext (congrArg (torusPoint _ _)
    (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)))

/-- A circle factor of the three-torus bounds no surface, and its exterior has a closure by an
annulus that keeps the meridian. -/
theorem exists_bareClosure : ∃ (Z : Type) (_ : TopologicalSpace Z)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z)
    (oZ : Manifold.Orientation (𝓡 3) Z) (K : Knot.Link (𝓡 3) Z 1) (C : Sutured.KnotClosure K oZ),
    (∀ F, ¬ Knot.IsSeifertSurface K F) ∧ C.closure.genusT = 0 ∧
      ∀ i z, C.closure.inclM (C.sutures.collar i (z, 1)) =
        C.closure.inclM (C.sutures.collar i (z, -1)) :=
  have ⟨_, hT⟩ := exists_tube_torusCircle (Manifold.FlatTorus.orientation 3)
  ⟨_, _, _, _, _, _, bareClosure hT not_isSeifertSurface_torusCircle,
    not_isSeifertSurface_torusCircle, rfl, inclM_collar_bareClosure _ _⟩

end Supplements

end
