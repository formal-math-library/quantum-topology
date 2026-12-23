import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartSquare
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory

/-!
# The universal pair of maps out of a chart of bundles

In the category of families on two charts a chart affine and smooth over the stack of bundles has a
universal pair of maps out of it, the first over a smooth map of algebras.

## Main results

* `LanglandsSpectral.ChartFamily.exists_universalPair`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral.ChartFamily

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
  [Algebra k R] {TR : TwoChartTorsor H C.toTwoChartCurve R}

/-- **A chart of bundles has a universal pair of maps**, the first over a smooth map. -/
theorem exists_universalPair (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj) :
    ∃ (c : ChartFamily H C.toTwoChartCurve) (u₀ u₁ : ⟨CommAlgCat.of k R, TR⟩ ⟶ c),
      ((ChartFamily.algebra H C.toTwoChartCurve).map u₀).hom.toRingHom.Smooth ∧
      ∀ b (φ₀ φ₁ : (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) ⟶ b),
        ∃! m : c ⟶ b, u₀ ≫ m = φ₀ ∧ u₁ ≫ m = φ₁ := by
  obtain ⟨A, _, _, a, b, U, u, v, hb, huniv⟩ := exists_smooth_square M hM TR
  let c : ChartFamily H C.toTwoChartCurve := ⟨CommAlgCat.of k A, U⟩
  let u₀ : (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) ⟶ c :=
    ⟨CommAlgCat.ofHom b, v⟩
  let u₁ : (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) ⟶ c :=
    ⟨CommAlgCat.ofHom a, u⟩
  refine ⟨c, u₀, u₁, hb, fun b' φ₀ φ₁ => ?_⟩
  obtain ⟨g, ⟨w, hu, hv⟩, huq⟩ :=
    huniv b'.base φ₁.base.hom φ₀.base.hom b'.family φ₁.map φ₀.map
  refine ⟨⟨CommAlgCat.ofHom g, w⟩, ⟨hom_ext_of_agrees hv, hom_ext_of_agrees hu⟩, fun m hm => ?_⟩
  have h₀ : (m.map.comp v).Agrees φ₀.map := by
    obtain rfl := hm.1
    exact Hom.agrees_rfl _
  have h₁ : (m.map.comp u).Agrees φ₁.map := by
    obtain rfl := hm.2
    exact Hom.agrees_rfl _
  exact hom_ext_of_agrees (u.agrees_of_comp (huq _ ⟨m.map, h₁, h₀⟩) (h₁.trans hu.symm))

end LanglandsSpectral.ChartFamily

end
