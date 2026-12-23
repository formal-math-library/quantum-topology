/-
Geodesic lines of hyperbolic 3-space as isometric copies of the real line.
-/
import Canon.Hyperbolic.Geodesic
import Canon.Lemmas.Hyperbolic.GeodesicLine

/-!
# Geodesic lines and the hyperbolic distance

Geodesic lines are defined by their shape in the upper half-space: vertical half-lines and
half-circles orthogonal to the boundary plane.  The hyperbolic distance knows them as well.

## Main results

* `Hyperbolic.isGeodesicLine_iff_nonempty_isometryEquiv`: the geodesic lines are the subsets
  isometric to the real line.
-/

namespace Hyperbolic

/-- A subset of hyperbolic 3-space is a geodesic line, `Hyperbolic.IsGeodesicLine`, if and only if
the hyperbolic distance makes it isometric to the real line. -/
theorem isGeodesicLine_iff_nonempty_isometryEquiv (L : Set UpperHalfSpace) :
    IsGeodesicLine L ↔ Nonempty (ℝ ≃ᵢ L) := by
  refine (Geodesic.verticalLine_or_halfCircle_iff L).trans ⟨?_, fun ⟨e⟩ => ?_⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨γ, hγ, h⟩ := Geodesic.exists_isometry_range_eq g
    exact h ▸ ⟨hγ.isometryEquivOnRange⟩
  · obtain ⟨g, hg⟩ :=
      Geodesic.exists_range_eq_image_axis_of_isometry (isometry_subtype_coe.comp e.isometry)
    exact ⟨g, by rw [← hg, e.surjective.range_comp, Subtype.range_coe]⟩

end Hyperbolic
