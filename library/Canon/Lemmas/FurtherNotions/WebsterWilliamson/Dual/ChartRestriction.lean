import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.Parts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AffineCovers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartExact

/-!
# Images on charts over smooth algebras

Let `u` be a smooth map from an algebra `B` to an algebra `C`. A smooth map to a quotient stack from
a closed subscheme of the spectrum of `B` gives one from a closed subscheme of the spectrum of `C`.
The inverse image on the spectrum of `C` of the direct image for the first map is the direct image
for the second map.

## Main definitions

* `RefinedNotions.inverseImageId`: the inverse image under the identity.
* `RefinedNotions.chartImageRestriction`: the direct images of Weil systems.
* `RefinedNotions.chartImageRestrictionObj`: the derived direct images.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack LisseEtale DerivedCategory
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

section Identity

variable {k : Type} [Field k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F] (R : Type)
  [CommRing R]

/-- The inverse image of sheaves under the identity. -/
def sheafInverseImageId [Algebra.IsSeparable k F] :
    sheafInverseImage F (Map.isSmooth_id (S := S)) R ≅ 𝟭 _ :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun ⟨⟨⟨_, _, _⟩, _⟩⟩ ↦ Iso.refl _) fun {p q} f ↦ by
      obtain ⟨⟨⟨_, _, _⟩, _⟩⟩ := p
      obtain ⟨⟨⟨_, _, _⟩, _⟩⟩ := q
      exact (Category.comp_id _).trans (Category.id_comp _).symm)) fun f ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨⟨⟨_, _, _⟩, _⟩⟩ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))

theorem sheafInverseImageId_conj [Algebra.IsSeparable k F] (σ : F ≃ₐ[k] F)
    (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) :
    ((conj σ).sheafPushforwardContinuous _ (lisseEtaleTopology S F) (lisseEtaleTopology S F)).map
      ((sheafInverseImageId F R).hom.app K) =
    (inverseImageConj F (Map.isSmooth_id (S := S)) R σ).hom.app K ≫
      (sheafInverseImageId F R).hom.app (((conj σ).sheafPushforwardContinuous _
        (lisseEtaleTopology S F) (lisseEtaleTopology S F)).obj K) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨⟨⟨_, _, _⟩, _⟩⟩ ↦
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)))

/-- The inverse image of Weil systems under the identity. -/
def inverseImageId [Fintype k] [Algebra.IsAlgebraic k F] :
    Weil.inverseImage F (Map.isSmooth_id (S := S)) R ≅ 𝟭 _ :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (isoWhiskerLeft V.obj.a (sheafInverseImageId F R) ≪≫ Functor.rightUnitor _)
      (NatTrans.ext (funext fun n ↦ by
        have h₁ := sheafInverseImageId_conj F R (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm
          (V.obj.a.obj n)
        have h₂ := (sheafInverseImageId F R).hom.naturality (V.obj.str.app n)
        refine (congrArg (· ≫ _) ((Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·)
          (CategoryTheory.Functor.map_id _ _)).trans ((Category.comp_id _).trans h₁)))).trans ?_
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (_ ≫ ·) (Category.comp_id _).symm))))) fun f ↦
    ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun n ↦
      (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (((sheafInverseImageId F R).hom.naturality (f.hom.f.app n)).trans
          (congrArg (· ≫ _) (Category.comp_id _).symm)))))

end Identity

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {B C : Type} [CommRing B]
  [CommRing C] [Algebra k B] [Algebra k C] {u : B →ₐ[k] C} (hu : u.toRingHom.FormallySmooth)
  {I : Ideal B} {J : Ideal C} (hJ : I.map u = J) {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

/-- The image of a Weil system on a chart over the spectrum of a smooth algebra. -/
def chartImageRestriction (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type)
    [CommRing R] : chartImage F hx R ⋙ Weil.inverseImage F (isSmooth_affineMap hu) R ≅
      chartImage F (isSmooth_mapPoint_quotientMap hu hJ hx) R :=
  chartImageBaseChange F hu hJ Map.isSmooth_id hx (isSmooth_mapPoint_quotientMap hu hJ hx) (g := 1)
    (one_smul _ _) R ≪≫ isoWhiskerRight (inverseImageId F R) _ ≪≫ leftUnitor _

variable {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {O : Type} [CommRing O]

/-- The image of a complex on a chart over the spectrum of a smooth algebra. -/
def chartImageRestrictionObj (K : Plus (WeilSystem S F O)) :
    (Weil.inverseImage F (isSmooth_affineMap hu) O).mapDerivedPlus.obj
      ((chartImage F hx O).mapDerivedPlus.obj K) ≅
        (chartImage F (isSmooth_mapPoint_quotientMap hu hJ hx) O).mapDerivedPlus.obj K :=
  ((Functor.mapDerivedPlusComp (chartImage F hx O)
    (Weil.inverseImage F (isSmooth_affineMap hu) O)).app K).symm ≪≫
      (NatIso.mapDerivedPlus (chartImageRestriction hu hJ hx F O)).app K

end RefinedNotions
