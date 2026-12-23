import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartDuals
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DualComparison
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SchemeMaps

/-!
# The Verdier dual on charts that are smooth schemes

A smooth scheme with a smooth map to a quotient stack is a chart, as a closed subscheme of itself.
There the Verdier dual of a constructible complex is the inverse image of its dual on the stack, up
to an isogeny.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_chartImage_dualHomology_iso`: the duals of Weil systems.
* `FurtherNotions.WebsterWilliamson.exists_isogenies_chartImage`: the Verdier dual.
-/

open CategoryTheory DerivedCategory Opposite WebsterWilliamson QuotientStack
open RefinedNotions StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {S : QuotientStack k} {B : Type} [CommRing B] [Algebra k B] {x : S.Points (B ⧸ (⊥ : Ideal B))}
  (hx : IsSmooth x)

/-- On a chart that is a scheme itself, the dual of the inverse image of a complex is the inverse
image of its dual. -/
theorem nonempty_chartImage_dualHomology_iso {O : Type} [CommRing O] {ℓ : ℕ}
    {K : Plus (WeilSystem S F O)} (hK : cohomologyProperty (cartesianSystem S F O) K) (j : ℤ) :
    Nonempty ((Weil.chartImage F hx O).obj ((Weil.dualHomology S F O ℓ j).obj (op K)) ≅
      (Weil.dualHomology (affineStack k B) F O ℓ j).obj
        (op ((Weil.chartImage F hx O).mapDerivedPlus.obj K))) := by
  let a := (AlgEquiv.quotientBot k B).symm
  obtain ⟨y, hy, rfl⟩ : ∃ y, ∃ _ : S.IsSmooth y, mapPoint (Ideal.Quotient.mkₐ k ⊥) y = x :=
    ⟨mapPoint (a.symm : _ →ₐ[k] B) x,
      hx.mapPoint _ (RingHom.Etale.of_bijective a.symm.bijective).formallyEtale,
      (mapPoint_comp _ _ x).symm.trans (a.comp_symm ▸ mapPoint_id x)⟩
  let c := ofPointChartIso F hy O hx
  obtain ⟨e⟩ := nonempty_dualHomology_obj_iso (ℓ := ℓ) (isSmooth_ofPoint hy) hK j
  exact ⟨c.symm.app _ ≪≫ e ≪≫ (Weil.dualHomology _ F O ℓ j).mapIso
    ((NatIso.mapDerivedPlus c).symm.app K).op⟩

variable [S.IsAlgebraic] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- On a chart that is a scheme itself, the Verdier dual of a constructible complex is the inverse
image of its dual on the stack, up to an isogeny. -/
theorem exists_isogenies_chartImage (L : (Adic.constructibleComplex S F E).FullSubcategory)
    (j : ℤ) :
    ∃ φ : (Adic.verdierDual F E hx j).obj (op L.obj) ⟶ (Weil.chartImage F hx (IntegerRing E)).obj
      ((Weil.dualHomology S F (IntegerRing E) ℓ j).obj
        (op ((adicι S F E).mapDerivedPlus.obj L.obj))), MorphismProperty.isogenies _ ℓ φ := by
  obtain ⟨e⟩ := nonempty_chartImage_dualHomology_iso (ℓ := ℓ) hx
    (cohomologyProperty_cartesianSystem (latticeComplex_mapDerivedPlus S F E L)) j
  exact exists_isogenies_of_iso (Adic.exists_isogenies_verdierDual hx L.property j) (.refl _) e.symm

end FurtherNotions.WebsterWilliamson
