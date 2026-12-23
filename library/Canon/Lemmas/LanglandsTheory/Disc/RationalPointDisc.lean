import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsSpectral.HK.DiscMonogenic
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.Lemmas.LanglandsStatement.Hecke.ChartDisc

/-!
# Restriction from the disc to the punctured disc

Restriction of functions on punctured discs extends the restriction of functions on discs.  The
power series and the Laurent series at one point are in `PuncturedDiscLaurent`.

## Main results

* `LanglandsTheory.toPuncturedAt_functionsMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Restriction of functions on punctured discs extends that of functions on discs. -/
theorem toPuncturedAt_functionsMap {D D' : PuncturedDiscData X} (f : D ⟶ D') :
    toPuncturedAt D.tuple D.puncturedLabels ≫ PuncturedDiscData.functionsMap f =
      (PuncturedDiscData.isSubtuple f).discMap ≫ toPuncturedAt D'.tuple D'.puncturedLabels :=
  ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap (PuncturedDiscData.puncturedAt_le f)

end LanglandsTheory
