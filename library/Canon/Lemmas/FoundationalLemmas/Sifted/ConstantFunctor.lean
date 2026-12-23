import Canon.InfinityCat.SiftedColimitPreservation
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Constant functors preserve sifted colimits

A constant diagram of sifted shape has its value as colimit, so every constant functor to a
quasicategory preserves sifted colimits (Lurie, *Higher topos theory*, Corollary 4.4.4.10).  In
particular preservation of sifted colimits does not see the empty colimit.

## Main results

* `FoundationalLemmas.Sifted.preservesSiftedColimits_const`: constant functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas.Sifted

/-- A functor constant at an object of a quasicategory preserves small sifted colimits. -/
theorem preservesSiftedColimits_const {X Y : SSet.{u}} [Quasicategory Y] (y : Y _⦋0⦌) :
    InfinityCat.PreservesSiftedColimits.{w} (SSet.const y : X ⟶ Y) := by
  intro K _ hK p c _
  rw [InfinityCat.mapsToColimit_iff_isColimitCocone, comp_const, SSet.const_app_vertex]
  exact isColimitCocone_const_of_isSifted hK y

end FoundationalLemmas.Sifted
