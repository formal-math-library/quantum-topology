import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.InverseImageForms
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekCrystalsInverseImage

/-!
# Pullback of sheaves on complexes of modules over the operators

For a map of smooth affine schemes, the pullback of the sheaf of a complex of modules over the
operators maps naturally to the sheaf of the inverse image of the complex, by an isomorphism at
K-projective complexes.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Gaitsgory and Rozenblyum, Crystals and D-modules, arXiv:1111.2087, Remark 5.5.6; Miličić,
Lectures on Algebraic Theory of D-Modules; Schnell, Algebraic D-modules (lecture notes).

## Main results

* `LanglandsSpectral.CurveClasses.exists_pullbackComparison`: the natural map.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory
open InfinityCat InfinityFoundations AlgebraicGeometry CobordismGeneral.Localisation
open DerivedGeometry DerivedGeometry.SmoothCrystals
open LanglandsStatement (schemeDeRham)
open CochainComplex (SemifreeResolution.functor SemifreeResolution.augmentation)

namespace LanglandsSpectral.CurveClasses

attribute [local instance] functionsModule

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  [CommRing B] [Algebra k B] [Algebra.Smooth k B] [Algebra A B] [IsScalarTower k A B]
  {X Y : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ X)
  (q : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ Y) [IsIso q]
  [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] (f : Y ⟶ X)
  (hf : q ≫ f =
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (structureMap k A B)).op ≫ p)
  {cA : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k A)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham X)}
  (hcA : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
    (ModuleCat.{u} (differentialOperators k A)) (ComplexShape.up ℤ))) cA)
  (hA : AreNaturallyEquivalent (cA ≫ restrictSchemeDeRham p)
    (PointModels.crystalSections (PointModels.isResolved_standard k A) ≫ restrictFiniteType k A))
  {cB : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham Y)}
  (hcB : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
    (ModuleCat.{u} (differentialOperators k B)) (ComplexShape.up ℤ))) cB)
  (hB : AreNaturallyEquivalent (cB ≫ restrictSchemeDeRham q)
    (PointModels.crystalSections (PointModels.isResolved_standard k B) ≫ restrictFiniteType k B))
  {HA : CochainComplex (ModuleCat.{u} (differentialOperators k A)) ℤ ⥤
    hoFunctor.obj (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1})}
  (hHA : nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA) = HA)
  {HB : CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ ⥤
    hoFunctor.obj (Prestack.QCoh (schemeDeRham Y) : SSet.{u + 1})}
  (hHB : nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cB) = HB)

include hf hcA hA hcB hB hHA hHB in
/-- **Pullback of sheaves maps to the inverse image**, by an isomorphism at K-projective
complexes. -/
theorem exists_pullbackComparison :
    ∃ τ : HA ⋙ (hoFunctor.map (Prestack.underlyingPullback
          (ReductionPoint.schemeDeRhamPrestackMap f))).toFunctor ⟶
        pullComplexes k A B ⋙ HB,
      ∀ K, K.IsKProjective → IsIso (τ.app K) := by
  subst hHA hHB
  have := quasicategory_dgAlgebra k
  let : HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  let : HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have := (Prestack.isStableCategory_qcoh (schemeDeRham X)).quasicategory
  have := (Prestack.isStableCategory_qcoh (schemeDeRham Y)).quasicategory
  let DA := differentialOperators k A
  let DB := differentialOperators k B
  let HA := nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA)
  let HB := nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cB)
  have : HA.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    isLocalization_nerveToHo_comp hcA
  have : HB.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    isLocalization_nerveToHo_comp hcB
  let eA : DerivedCategory.Q ⋙ _ ≅ HA := Localization.compUniqFunctor DerivedCategory.Q HA
    (HomologicalComplex.quasiIso (ModuleCat.{u} DA) (ComplexShape.up ℤ))
  let eB : DerivedCategory.Q ⋙ _ ≅ HB := Localization.compUniqFunctor DerivedCategory.Q HB
    (HomologicalComplex.quasiIso (ModuleCat.{u} DB) (ComplexShape.up ℤ))
  obtain ⟨G, _, _, _, -, -, ⟨eG⟩, ⟨ν⟩⟩ := exists_inverseImage_crystals (A := A) (B := B) p q f hf
    (isEquivalence_toAnimated k) (cA := cA) hA eA (cB := cB) hB eB
  let P := (hoFunctor.map (Prestack.underlyingPullback
    (ReductionPoint.schemeDeRhamPrestackMap f))).toFunctor
  let e : HA ⋙ P ≅ (SemifreeResolution.functor DA ⋙ pullComplexes k A B) ⋙ HB :=
    Functor.isoWhiskerRight eA.symm P ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft DerivedCategory.Q ν.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eG _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (SemifreeResolution.functor DA ⋙ pullComplexes k A B) eB
  refine ⟨e.hom ≫ Functor.whiskerRight
    (Functor.whiskerRight (SemifreeResolution.augmentation DA) (pullComplexes k A B)) HB,
      fun K hK => ?_⟩
  have := CochainComplex.SemifreeResolution.quasiIso_augmentation_app DA K
  have : ((𝟭 (CochainComplex (ModuleCat.{u} DA) ℤ)).obj K).IsKProjective := hK
  have : ((SemifreeResolution.functor DA).obj K).IsKProjective :=
    CochainComplex.SemifreeResolution.isKProjective_complex K
  obtain ⟨e', he'⟩ :=
    (CochainComplex.IsKProjective.quasiIso_iff ((SemifreeResolution.augmentation DA).app K)).1
      inferInstance
  have : QuasiIso ((pullComplexes k A B).map ((SemifreeResolution.augmentation DA).app K)) := by
    rw [← he']
    exact ((inverseImage k A B).mapHomotopyEquiv e').quasiIso_hom
  have : IsIso (HB.map ((pullComplexes k A B).map
      ((SemifreeResolution.augmentation DA).app K))) :=
    Localization.inverts HB (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _ this
  exact IsIso.comp_isIso' inferInstance this

end LanglandsSpectral.CurveClasses

end
