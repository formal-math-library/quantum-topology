import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory
import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps

/-!
# Families of torsors on two charts as a prestack in groupoids

Families on two charts have base changes along every map of algebras and every map of families
makes its target a base change, so they form a prestack in groupoids over the algebras.

## Main definitions

* `LanglandsSpectral.chartFamilies`: the prestack.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (C : TwoChartCurve k)

/-- **The prestack of families of torsors on two charts.** -/
def chartFamilies : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (ChartFamily.algebra H C)
  exists_lift a S f :=
    let T := (a.family.exists_hom f.hom).choose
    let φ : a ⟶ ⟨S, T⟩ := ⟨f, (a.family.exists_hom f.hom).choose_spec.some⟩
    ⟨⟨S, T⟩, φ, IsHomLift.map (ChartFamily.algebra H C) φ⟩
  isStronglyCocartesian {a b} φ :=
    ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} g ψ h => by
    obtain ⟨e, he⟩ := φ.map.exists_agrees_factor (χ := g.hom) (χ' := ψ.base.hom)
      (congrArg CommAlgCat.Hom.hom h).symm ψ.map
    refine ⟨⟨g, e⟩, ⟨rfl, ChartFamily.hom_ext_of_agrees he⟩, fun χ hχ => ?_⟩
    obtain ⟨rfl, hc⟩ := hχ
    refine ChartFamily.hom_ext_of_agrees (φ.map.agrees_of_comp rfl (Hom.Agrees.trans ?_ he.symm))
    rw [← hc]
    exact Hom.agrees_rfl _

end LanglandsSpectral

end
