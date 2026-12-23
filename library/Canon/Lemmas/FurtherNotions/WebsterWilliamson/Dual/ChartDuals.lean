import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CartesianImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartRestriction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothInverseImage

/-!
# The duals on charts and smooth base change

Let a chart of a quotient stack be a closed subscheme of the spectrum of `B`, and let `C` be a
smooth algebra over `B`. The dual on the spectrum of `B` of the direct image of a complex has as its
inverse image on the spectrum of `C` the dual of the direct image from the part of the chart over
`C`.

## Main results

* `RefinedNotions.nonempty_dualHomology_obj_iso`: the dual of one complex and smooth inverse images.
* `RefinedNotions.nonempty_dualHomology_chartImage_iso`: the duals on the charts.
* `RefinedNotions.nonempty_dualHomology_baseChange_iso`: the duals on the charts of the source of a
  smooth map of quotient stacks.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack DerivedCategory Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

/-- The value of a natural isomorphism for one object. -/
theorem nonempty_iso_of_const {A A' C C' : Type*} [Category* A] [Category* A'] [Category* C]
    [Category* C'] {X : C} {H : Cᵒᵖ ⥤ A} {J : A ⥤ A'} {T : C ⥤ C'} {H' : C'ᵒᵖ ⥤ A'}
    (h : Nonempty (((Functor.const (Discrete Unit)).obj X).op ⋙ H ⋙ J ≅
      ((Functor.const (Discrete Unit)).obj X ⋙ T).op ⋙ H')) :
    Nonempty (J.obj (H.obj (op X)) ≅ H'.obj (op (T.obj X))) :=
  ⟨h.some.app (op ⟨⟨⟩⟩)⟩

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] {ℓ : ℕ} {φ : Map T S} (hφ : φ.IsSmooth)
  {K : Plus (WeilSystem S F O)} (hK : cohomologyProperty (cartesianSystem S F O) K)

include hK

/-- The dual of a complex commutes with the inverse image for a smooth map. -/
theorem nonempty_dualHomology_obj_iso (j : ℤ) :
    Nonempty ((Weil.inverseImage F hφ O).obj ((dualHomology S F O ℓ j).obj (op K)) ≅
      (dualHomology T F O ℓ j).obj (op ((Weil.inverseImage F hφ O).mapDerivedPlus.obj K))) :=
  nonempty_iso_of_const (nonempty_dualHomology_inverseImage_iso hφ
    ((Functor.const (Discrete Unit)).obj K) (fun _ ↦ hK) ℓ j)

variable {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C] {u : B →ₐ[k] C}
  (hu : u.toRingHom.FormallySmooth) {I : Ideal B} {J : Ideal C} (hJ : I.map u = J)
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

/-- The dual of the direct image from a chart commutes with smooth base change. -/
theorem nonempty_dualHomology_chartImage_iso (j : ℤ) :
    Nonempty ((Weil.inverseImage F (isSmooth_affineMap hu) O).obj
      ((dualHomology (affineStack k B) F O ℓ j).obj
        (op ((chartImage F hx O).mapDerivedPlus.obj K))) ≅
      (dualHomology (affineStack k C) F O ℓ j).obj
        (op ((chartImage F (isSmooth_mapPoint_quotientMap hu hJ hx) O).mapDerivedPlus.obj K))) := by
  obtain ⟨e⟩ := nonempty_dualHomology_obj_iso (ℓ := ℓ) (isSmooth_affineMap hu)
    (cohomologyProperty_cartesianSystem_chartImage hx hK) j
  exact ⟨e ≪≫ (dualHomology _ F O ℓ j).mapIso (chartImageRestrictionObj hu hJ hx K).symm.op⟩

/-- The dual of the direct image from a chart of the source of a smooth map. -/
theorem nonempty_dualHomology_baseChange_iso {y : T.Points (C ⧸ J)} (hy : IsSmooth y)
    {g : S.Group (C ⧸ J)} (hg : g • φ.onPoints y =
      mapPoint (Ideal.quotientMapₐ J u (Ideal.map_le_iff_le_comap.1 hJ.le)) x) (j : ℤ) :
    Nonempty ((Weil.inverseImage F (isSmooth_affineMap hu) O).obj
      ((dualHomology (affineStack k B) F O ℓ j).obj
        (op ((chartImage F hx O).mapDerivedPlus.obj K))) ≅
      (dualHomology (affineStack k C) F O ℓ j).obj (op ((chartImage F hy O).mapDerivedPlus.obj
        ((Weil.inverseImage F hφ O).mapDerivedPlus.obj K)))) := by
  obtain ⟨e⟩ := nonempty_dualHomology_obj_iso (ℓ := ℓ) (isSmooth_affineMap hu)
    (cohomologyProperty_cartesianSystem_chartImage hx hK) j
  exact ⟨e ≪≫ (dualHomology _ F O ℓ j).mapIso ((Functor.mapDerivedPlusSquare _ _ _ _
    (chartImageBaseChange F hu hJ hφ hx hy hg O)).app K).symm.op⟩

end RefinedNotions
