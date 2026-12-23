import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.MarkedFamiliesLocal

/-!
# Descent of coCartesian sections as locality of marked families

For a map `χ : D ⟶ S` and a simplicial subset `R` of `L` over `D`, coCartesian sections over `L`
descend to `R` exactly when restriction to `R` of maps over `D` into every left fibration of
marked families is a trivial fibration.  So descent of sections spreads as restriction into left
fibrations does, for instance from covers of affines to covers of prestacks.

## Main results

* `InfinityCat.MarkedPair.Descends.restricts_markedFamilies`
* `InfinityCat.MarkedPair.descends_of_restricts_markedFamilies`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.MarkedPair

open LeftLocalization (Restricts subι)

variable {X S D L : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {χ : D ⟶ S} {p : L ⟶ D}
  {R : L.Subcomplex}

/-- Where sections descend to a simplicial subset, marked families restrict trivially to it. -/
theorem Descends.restricts_markedFamilies (hq : IsCoCartesianFibration q)
    (h : Descends q (p ≫ χ) R.ι) (T : SSet.{u}) :
    Restricts (subι p R) (Over.mk (markedFamiliesProj q χ T)) := by
  have hR : Subcomplex.range R.ι = R := Subfunctor.range_ι R
  rw [descends_iff_extends hq, hR, extends_iff_isStablyExtendable] at h
  exact InfinityCat.restricts_markedFamilies hq h T

/-- Where all marked families restrict trivially to a simplicial subset, sections descend to
it. -/
theorem descends_of_restricts_markedFamilies (hq : IsCoCartesianFibration q)
    (h : ∀ T : SSet.{u}, Restricts (subι p R) (Over.mk (markedFamiliesProj q χ T))) :
    Descends q (p ≫ χ) R.ι := by
  have hR : Subcomplex.range R.ι = R := Subfunctor.range_ι R
  rw [descends_iff_extends hq, hR, extends_iff_isStablyExtendable]
  exact isStablyExtendable_of_restricts hq h

end InfinityCat.MarkedPair
