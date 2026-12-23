import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.LanglandsTheory.Sections.OperationTransport
import Canon.Lemmas.LanglandsTheory.Sections.ProjectionComposite
import Canon.Lemmas.LanglandsTheory.Sections.Proofs.BaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators

/-!
# Global sections on colours

The dg points of the point are the dg algebras, so pullback of sections from the dg algebras to
the dg points of a perfect Artin stack is pullback of sheaves from the point.  On colours it has a
right adjoint with invertible projection maps.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition
3.10; Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.exists_colourGlobalSections`: the adjunction.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsSpectral
open DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

noncomputable section

namespace LanglandsTheory.Sections

/-- Equal symmetric monoidal functors give the same maps of categories of operators. -/
theorem ofSymMon_congr {C D : SymmetricMonoidalInfinityCategory.{u}} {f g : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) (hg : IsSymmetricMonoidalFunctor C D g) (h : f = g) :
    ofSymMon hf = ofSymMon hg := by
  subst h
  rfl

variable {B E : SSet.{u}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{u}} (hq : IsCoCartesianFamily p)
  {K K' : SSet.{u}} {a : K ⟶ B} {a' : K' ⟶ B}

include hq in
/-- Pullback of colours along an isomorphism of spaces is an equivalence. -/
theorem isEquivalence_colourFunctor_of_isIso (f : K' ⟶ K) [IsIso f] (hf : f ≫ a = a') :
    (colourFunctor (isOperatorCategory_sectionsIndex hq a)
      (isOperatorCategory_sectionsIndex hq a') (sectionsOperatorMap hq f hf)).IsEquivalence := by
  have hg : inv f ≫ a' = a := by rw [← hf, IsIso.inv_hom_id_assoc]
  have h₁ : (sectionsOperatorMap hq f hf).comp (sectionsOperatorMap hq (inv f) hg) =
      OperatorMap.id (sectionsIndex p a) := OperatorMap.ext' (by
    refine (sectionsFunctor_comp p f hf (inv f) hg).trans ?_
    exact (sectionsFunctor_congr p (IsIso.inv_hom_id f) _ (Category.id_comp a)).trans
      (sectionsFunctor_id a))
  have h₂ : (sectionsOperatorMap hq (inv f) hg).comp (sectionsOperatorMap hq f hf) =
      OperatorMap.id (sectionsIndex p a') := OperatorMap.ext' (by
    refine (sectionsFunctor_comp p (inv f) hg f hf).trans ?_
    exact (sectionsFunctor_congr p (IsIso.hom_inv_id f) _ (Category.id_comp a')).trans
      (sectionsFunctor_id a'))
  let hA := isOperatorCategory_sectionsIndex hq a
  let hA' := isOperatorCategory_sectionsIndex hq a'
  exact (CategoryTheory.Equivalence.mk (colourFunctor hA hA' (sectionsOperatorMap hq f hf))
    (colourFunctor hA' hA (sectionsOperatorMap hq (inv f) hg))
    ((colourFunctorId hA).symm ≪≫ (colourFunctorCongr hA hA h₁).symm ≪≫
      colourFunctorComp hA hA' hA _ _)
    ((colourFunctorComp hA' hA hA' _ _).symm ≪≫ colourFunctorCongr hA' hA' h₂ ≪≫
      colourFunctorId hA')).isEquivalence_functor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

attribute [local instance] DivisionRing.toRatAlgebra

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- Pullback of sheaves is pullback of sections on the dg points. -/
theorem pullback_eq_sectionsPullback [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    Prestack.pullback f =
      sectionsPullback (moduleFamilyProj k) (dgPointsMap f) (dgPointsMap_algebra f) :=
  (coCartesianSectionsRestrict_eqToHom (moduleFamilyProj k) (dgPointsMap f)
    (dgPointsMap_algebra f)).trans rfl

omit [Quasicategory (DGAlgebra k)] in
include hm in
/-- **Global sections on colours**: pullback of sections from the dg algebras to the dg points of
a perfect Artin stack has a right adjoint with invertible projection maps. -/
theorem exists_colourGlobalSections [Quasicategory (DGAlgebra k)] {Y : Prestack k}
    (hY : IsPerfectArtinStack Y) :
    ∃ (Γ : Colours (isOperatorCategory_sectionsIndex hm (dgPoints.algebra Y)) ⥤
        Colours (isOperatorCategory_sectionsIndex hm (𝟙 (DGAlgebra k))))
      (adj : colourFunctor (isOperatorCategory_sectionsIndex hm (𝟙 (DGAlgebra k)))
        (isOperatorCategory_sectionsIndex hm (dgPoints.algebra Y))
        (sectionsOperatorMap hm (dgPoints.algebra Y) (Category.comp_id _)) ⊣ Γ),
      ∀ Z A, IsIso (adj.projectionMap Z A) := by
  obtain ⟨⟨G, ⟨adjG⟩⟩, hG⟩ := exists_globalSections hm hY
  let α := dgPoints.algebra (point k)
  have : IsIso α := MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms SSet.{u + 1})
    (isPullback_dgPoints (point k))
    (inferInstanceAs (IsIso (𝟙 (animatedAlgebras k : SSet.{u + 1}))))
  let h₁ := isOperatorCategory_sectionsIndex hm (𝟙 (DGAlgebra k))
  let h₂ := isOperatorCategory_sectionsIndex hm α
  let h₃ := isOperatorCategory_sectionsIndex hm (dgPoints.algebra Y)
  let R₁ := sectionsOperatorMap hm α (Category.comp_id α)
  let R₂ := sectionsOperatorMap hm (dgPointsMap (toPoint Y)) (dgPointsMap_algebra (toPoint Y))
  let F₁ := colourFunctor h₁ h₂ R₁
  let F₂ := colourFunctor h₂ h₃ R₂
  have : F₁.IsEquivalence := isEquivalence_colourFunctor_of_isIso hm α (Category.comp_id α)
  let adj₁ : F₁ ⊣ F₁.asEquivalence.inverse := F₁.asEquivalence.toAdjunction
  -- the adjunction from the point
  have hR : ofSymMon (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm Y)
      (isSymMonFunctor_pullback hm (toPoint Y)) = R₂ :=
    ofSymMon_congr (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm Y) _ _
      (pullback_eq_sectionsPullback (toPoint Y))
  have key : ∀ R₂' : OperatorMap (sectionsIndex (moduleFamilyProj k) α)
      (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra Y)),
      ofSymMon (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm Y)
        (isSymMonFunctor_pullback hm (toPoint Y)) = R₂' →
      ∃ (Γ₂ : Colours h₃ ⥤ Colours h₂) (adj₂ : colourFunctor h₂ h₃ R₂' ⊣ Γ₂),
        ∀ Z A, IsIso (adj₂.projectionMap Z A) := by
    rintro _ rfl
    have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hm (point k))
      (D := qcohMonoidal hm Y) (isSymMonFunctor_pullback hm (toPoint Y)) adjG
    let adj₂ := CategoryTheory.Adjunction.ofIsLeftAdjoint
      (colourFunctor (isOperatorCategory_homotopyIndex (qcohMonoidal hm (point k)))
        (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))
        (ofSymMon (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm Y)
          (isSymMonFunctor_pullback hm (toPoint Y))))
    exact ⟨_, adj₂, Operators.isIso_projectionMap (C := qcohMonoidal hm (point k))
      (D := qcohMonoidal hm Y) (isSymMonFunctor_pullback hm (toPoint Y)) adjG (hG G adjG).2 adj₂⟩
  obtain ⟨Γ₂, adj₂, hP⟩ := key R₂ hR
  -- the composite
  have hcomp : R₁.comp R₂ =
      sectionsOperatorMap hm (dgPoints.algebra Y) (Category.comp_id _) := OperatorMap.ext'
    ((sectionsFunctor_comp _ α (Category.comp_id α) (dgPointsMap (toPoint Y))
      (dgPointsMap_algebra _)).trans
        (sectionsFunctor_congr _ (dgPointsMap_algebra _) _ (Category.comp_id _)))
  let e := (colourFunctorComp h₁ h₂ h₃ R₁ R₂).symm ≪≫ colourFunctorCongr h₁ h₃ hcomp
  have : NatTrans.IsMonoidal e.hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      ((colourFunctorComp h₁ h₂ h₃ R₁ R₂).inv ≫ (colourFunctorCongr h₁ h₃ hcomp).hom))
  refine ⟨_, (adj₁.comp adj₂).ofNatIsoLeft e, fun Z A => ?_⟩
  have := isIso_projectionMap_of_isEquivalence adj₁ Z (Γ₂.obj A)
  have := hP (F₁.obj Z) A
  have := isIso_projectionMap_comp adj₁ adj₂ Z A
  exact isIso_projectionMap_ofNatIsoLeft (adj₁.comp adj₂) e Z A

end LanglandsTheory.Sections

end
