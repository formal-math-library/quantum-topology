/-
Complex points of a quotient glued from charts.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Points
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints

/-!
# Complex points of the quotient

Let charts modulo a linearly reductive group cover a stack over the complex numbers, and let a
scheme be glued from their quotients.  Its complex points in the quotient of a chart are the images
of the complex points of the chart.

## Main definitions

* `AlgebraicGeometry.QuotientCharts.Quotient.point`: the image of a complex point of a chart.
-/

noncomputable section

open CategoryTheory RightComodule StatementNotions.SchemePoints

namespace AlgebraicGeometry.QuotientCharts.Quotient

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Y : Type*} [Category Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of ℂ))} {ι : Type} {A : QuotientCharts H π ι} (Q : A.Quotient)

/-- The point of the quotient that is the image of a point of a chart. -/
def point (i : ι) (b : A.B i →ₐ[ℂ] ℂ) : analyticPoints Q.pt :=
  ⟨(algHomEquivSpec (b.comp (A.invariants i).val) ≫ Q.chart i).left,
    Over.w (algHomEquivSpec (b.comp (A.invariants i).val) ≫ Q.chart i)⟩

/-- The complex points in the image of a chart. -/
theorem exists_point_eq_iff [∀ i, Algebra.FiniteType ℂ (A.B i)] {μ : H →ₗ[ℂ] ℂ}
    (hμ : IsNormalizedIntegral μ) {i : ι} {p : analyticPoints Q.pt} :
    (∃ b, Q.point i b = p) ↔ basePoint p ∈ Set.range (Q.chart i).left := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, rfl⟩
  · obtain ⟨c, hc⟩ := Q.exists_comp_chart (K := ℂ) (p := Over.homMk (toHom p) p.2) h
    obtain ⟨b, rfl⟩ := (A.isAlgebraCoaction i).exists_point hμ c
    exact ⟨b, Subtype.ext (congrArg Over.Hom.left hc)⟩

end AlgebraicGeometry.QuotientCharts.Quotient
