import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback

/-!
# Pullback of sheaves as pullback of sections

Sheaves on a prestack are sections over its dg points, and their pullback along a map of prestacks
is that of sections along the map of dg points.

## Main results

* `LanglandsTheory.sectionsPullback_dgPointsMap`
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback of sheaves is pullback of sections along the map of dg points. -/
theorem sectionsPullback_dgPointsMap {X V : Prestack k} (φ : X ⟶ V) :
    sectionsPullback (moduleFamilyProj k) (Prestack.dgPointsMap φ)
        (Prestack.dgPointsMap_algebra φ) =
      Prestack.pullback φ := by
  refine (cancel_mono (coCartesianSections (moduleFamilyProj k) _).ι).1 ?_
  exact (sectionsPullback_ι _ _ _).trans (Prestack.pullback_ι φ).symm

end LanglandsTheory

end
