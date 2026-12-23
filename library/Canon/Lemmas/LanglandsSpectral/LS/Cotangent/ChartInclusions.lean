import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# The inclusions of the intersection into two charts of a curve

For a cover of a curve by two affine charts with affine intersection, the maps of the intersection
to the two charts.

## Main definitions

* `LanglandsSpectral.chartInl`, `LanglandsSpectral.chartInr`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands.Picard ClassicalLanglands

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- The inclusion of the intersection into the first chart. -/
abbrev chartInl : ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)) :
    Over (Spec (CommRingCat.of k))) ⟶ (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) :=
  algHomEquivSpec C.toTwoChartCurve.i₀

/-- The inclusion of the intersection into the second chart. -/
abbrev chartInr : ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)) :
    Over (Spec (CommRingCat.of k))) ⟶ (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) :=
  algHomEquivSpec C.toTwoChartCurve.i₁

end LanglandsSpectral

end
