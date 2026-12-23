import Canon.Lemmas.ClassicalLanglands.Fourier.DerivedEndofunctor
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.AffinePushforwardHomotopy

/-!
# Endofunctors of sheaves on stacks over pushforward along a homomorphism

Let `f : Y ⟶ X` be an affine flat homomorphism of group schemes over a ring, with `X` separated
and no functions on `Y` but constants.  A left adjoint endofunctor of the sheaves on the stack of
`Y` that commutes with pushforward along `f` is an equivalence of homotopy categories.  With
`InfinityCat.isEquivalence_of_forgetful_selfMap` this compares the transform of D-modules on an
abelian variety with any equivalence over the same forgetful square.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_selfMap_of_pushforward`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)] {E : SSet.{u + 1}}
  {q : E ⟶ Scheme.operatorBase (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k)))}
  {L : nerve (Scheme.KFlatTuple (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k)))) ⟶ E}
  (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k))) L q)
  [InnerFibration q] (hM : IsCoCartesianFamily (moduleFamilyProj k))
  (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
  {X Y : (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory}
  [X.obj.left.IsSeparated] [CompactSpace X.obj.left] [Y.obj.left.IsSeparated]
  [CompactSpace Y.obj.left]
  [HasDerivedCategory.{u + 1} (Scheme.Modules.qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (Scheme.Modules.qcProp Y.obj.left).FullSubcategory]
  (f : Y ⟶ X) [IsAffineHom f.hom.left] [GrpObj Y.obj] [GrpObj X.obj] [IsMonHom f.hom]
  [Flat f.hom.left]
  {uX : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (QCoh (F.obj X.obj) : SSet.{u + 1})}
  {uY : (Scheme.familyValue q Y : SSet.{u + 1}) ⟶ (QCoh (F.obj Y.obj) : SSet.{u + 1})}
  (hX : InfinityCat.IsEquivalence uX) (hY : InfinityCat.IsEquivalence uY)
  {F₁ : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ Scheme.familyValue q Y}
  (hF₁ : Scheme.IsFamilyPullback q f F₁)
  (hp : AreNaturallyEquivalent (F₁ ≫ uY) (uX ≫ underlyingPullback (F.map f.hom)))
  {P : underlyingQCat (qcohMonoidal hM (F.obj Y.obj)) ⟶
    underlyingQCat (qcohMonoidal hM (F.obj X.obj))}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback (F.map f.hom))) P)

include h hX hY hF₁ hp adj in
/-- **Endofunctors over pushforward along an affine homomorphism** are equivalences on homotopy
categories. -/
theorem isEquivalence_selfMap_of_pushforward
    (hΓ : Function.Surjective (Y.obj.hom.appTop : _ → Γ(Y.obj.left, ⊤)))
    {φ ψ : underlyingQCat (qcohMonoidal hM (F.obj Y.obj)) ⟶
      underlyingQCat (qcohMonoidal hM (F.obj Y.obj))} (aφ : InfinityCat.Adjunction φ ψ)
    (hφ : AreNaturallyEquivalent (φ.hom ≫ P.hom) P.hom) :
    (HoCat.functor φ).IsEquivalence := by
  have := (underlyingQCat (qcohMonoidal hM (F.obj X.obj))).property
  have := (underlyingQCat (qcohMonoidal hM (F.obj Y.obj))).property
  obtain ⟨i⟩ := nonempty_iso_mapDerivedCategory h hM F f hX hY hF₁ hp adj
  let eY := homotopyEquivalenceOfScheme h Y hY
  let eX := homotopyEquivalenceOfScheme h X hX
  obtain ⟨j⟩ := hφ.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at j
  let Φ := eY.inverse ⋙ (hoFunctor.map φ.hom).toFunctor ⋙ eY.functor
  let aHo : (hoFunctor.map φ.hom).toFunctor ⊣ (hoFunctor.map ψ.hom).toFunctor :=
    aφ.homotopyCategoryAdjunction
  let a : Φ ⊣ eY.inverse ⋙ (hoFunctor.map ψ.hom).toFunctor ⋙ eY.functor :=
    (((eY.symm.toAdjunction.comp aHo).comp eY.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _)).ofNatIsoRight (Iso.refl _)
  have hΦ : Φ.IsEquivalence := Scheme.Modules.isEquivalence_of_pushforward_comp f.hom hΓ a
    (i.symm ≪≫ Functor.isoWhiskerLeft eY.inverse (Functor.isoWhiskerRight j.symm eX.functor ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (hoFunctor.map φ.hom).toFunctor
          ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight eY.unitIso _ ≪≫
            Functor.associator _ _ _)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      (Functor.isoWhiskerLeft Φ i))
  have : (eY.inverse ⋙ (hoFunctor.map φ.hom).toFunctor ⋙ eY.functor).IsEquivalence := hΦ
  have : ((hoFunctor.map φ.hom).toFunctor ⋙ eY.functor).IsEquivalence :=
    Functor.isEquivalence_of_comp_left eY.inverse _
  exact Functor.isEquivalence_of_comp_right (hoFunctor.map φ.hom).toFunctor eY.functor

end DerivedGeometry.Prestack

end
