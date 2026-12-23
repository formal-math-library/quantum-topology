/-
Flat bundles as members of the families over the charts of a quotient.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaCharts
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Flat members of the charts

## Main definitions

* `UnitaryBundles.Cover.IsMember`: the flat bundle of a representation is the member at a point of the
  family over a chart.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MatrixGroups

namespace UnitaryBundles

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FinitePresentation ℂ A] {L J : Type} [CommRing L] [HopfAlgebra ℂ L]
  {O : ObjectProperty (Bun X ((Spec (.of A)).asOver (Spec (.of ℂ))))}
  {𝒜 : QuotientCharts L (O.ι ⋙ Bun.toBase) J}

/-- The flat bundle of the representation `ρ` is the member at `x` of the family over a chart. -/
def Cover.IsMember {Γ G : Type} [Group Γ] [Group G] {j : Γ →* SL(2, ℝ)}
    (U : Cover j C.toTwoChartCurve) (ι : G →* WithConv (A →ₐ[ℂ] ℂ)) (ρ : Γ →* G) {i : J}
    (x : 𝒜.B i →ₐ[ℂ] ℂ) : Prop :=
  ∃ (T : TwoChartTorsor A C.toTwoChartCurve (𝒜.B i)) (M : Model T) (f : M.obj ≅ (𝒜.obj i).obj),
    Bun.toBase.map f.hom ≫ (𝒜.base i).hom = 𝟙 _ ∧ U.IsFlatAt ι ρ T x

end UnitaryBundles

end
