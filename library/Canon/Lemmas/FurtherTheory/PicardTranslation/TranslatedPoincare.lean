import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.FurtherTheory.PicardTranslation.Translation
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.LanglandsSpectral.RK1.PointDeRham
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeWeight
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareMultiplicative

/-!
# A Poincaré bundle moved by a translation

The translation of the Picard stack by a line bundle multiplies a Poincaré bundle by its value at
that line bundle.

## Main definitions and results

* `FurtherTheory.PicardTranslation.translate N`: the translation by a line bundle `N`.
* `FurtherTheory.PicardTranslation.isPointwiseEquivalence_translate`: it is an equivalence.
* `FurtherTheory.PicardTranslation.isTensorOf_translate`: it takes `P` to `P ⊗ P_N`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement

namespace FurtherTheory.PicardTranslation

section Translation

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The points of `Spec k` over all algebras. -/
def groundFamily (k : Type u) [CommRing k] : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory where
  toFunctor := BasePoint.pointFunctor k
  w := rfl

/-- Maps to the de Rham prestack of `Spec k` are unique. -/
theorem hom_schemeDeRham_point_ext {W : Prestack k}
    (f g : W ⟶ schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))) : f = g := by
  have := LanglandsSpectral.isIso_proj_schemeDeRham_point k
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).proj).1
      ((Prestack.Hom.points_proj f).trans (Prestack.Hom.points_proj g).symm)))

variable (N : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
  (picardPrestack X).toBasedCategory)

/-- The translation `M ↦ M ⊗ N` of the Picard stack by a line bundle `N`, given as a map of `Spec k`
to the Picard stack. -/
abbrev translate : (picardPrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  picardTranslation X ((groundFamily k).comp N)

/-- Translations are equivalences on the points of the de Rham prestack. -/
theorem isPointwiseEquivalence_translate :
    Prestack.IsPointwiseEquivalence (ClassicalPrestack.deRhamMap (translate N)) :=
  ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
    isEquivalence_picardTranslation X _ R

/-- The product of a prestack with a pointwise equivalence gives an equivalence of sheaves. -/
theorem isEquivalence_qcohHo_map_prodMap [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)] (A : Prestack k) {D D' : Prestack k} {a : D ⟶ D'}
    (ha : Prestack.IsPointwiseEquivalence a) :
    (Prestack.qcohHo.map (Prestack.prod.map (𝟙 A) a).op).toFunctor.IsEquivalence := by
  refine ha.isEquivalence_qcohHo_map_of_isPullback (κ := Prestack.prod.map (𝟙 A) a)
    (β := Prestack.prod.snd A D) (φ := Prestack.prod.snd A D') ?_ ?_
  · exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback A.proj D'.proj) A.property
  · refine IsPullback.of_right (h₁₂ := Limits.pullback.fst A.proj D'.proj) (v₁₃ := A.proj)
      (h₂₂ := D'.proj) ?_ (Limits.pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback A.proj D'.proj)
    have h₁ : (Prestack.prod.map (𝟙 A) a).hom.left ≫ Limits.pullback.fst A.proj D'.proj =
        Limits.pullback.fst A.proj D.proj :=
      (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have h₂ : a.hom.left ≫ D'.proj = D.proj := Over.w a.hom
    exact (congrArg₂ (fun p q => IsPullback p (Limits.pullback.snd A.proj D.proj) A.proj q)
      h₁ h₂).mpr (IsPullback.of_hasPullback A.proj D.proj)

end Translation

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  (N : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
    (picardPrestack X).toBasedCategory)

omit [CharZero k] in
/-- The family at a map of `Spec k` is the constant one. -/
theorem comp_deRhamMap_groundFamily {Y : ClassicalPrestack k}
    (N : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      Y.toBasedCategory) {W : Prestack k} (p : W ⟶ Y.deRham) :
    p ≫ ClassicalPrestack.deRhamMap (Y.toFinal.comp ((groundFamily k).comp N)) =
      constantMap W N := by
  have h : ClassicalPrestack.deRhamMap (Y.toFinal.comp ((groundFamily k).comp N)) =
      ClassicalPrestack.deRhamMap (Y.toFinal.comp (groundFamily k)) ≫
        ClassicalPrestack.deRhamMap N :=
    (LanglandsTheory.deRhamMap_comp_eq (Y.toFinal.comp (groundFamily k)) N).symm
  exact (congrArg (p ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ClassicalPrestack.deRhamMap N) (hom_schemeDeRham_point_ext _ _)))

/-- The value `P_N` of a sheaf `P` on `LS × Pic_dR` at a line bundle `N` on the scheme. -/
abbrev valueAt (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌) : (Prestack.QCoh (localSystems X Z) : SSet.{u + 1}) _⦋0⦌ :=
  familyValue (𝟙 _) P (constantMap _ N)

/-- **A Poincaré bundle moved by a translation** is multiplied by its value at the line bundle. -/
theorem isTensorOf_translate (hP : HasPoincareLaws L a (picardTensor X) P) :
    IsTensorOf (Prestack.qcohProj _)
      ![P.1, ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X Z)
        (picardPrestack X).deRham)).app (op ⦋0⦌) (valueAt N P)).1]
      ((Prestack.underlyingPullback (Prestack.prod.map (𝟙 (localSystems X Z))
        (ClassicalPrestack.deRhamMap (translate N)))).app (op ⦋0⦌) P).1 := by
  let q := Prestack.prod.fst (localSystems X Z) (picardPrestack X).deRham
  let p := Prestack.prod.snd (localSystems X Z) (picardPrestack X).deRham
  let F := pairWith X ((groundFamily k).comp N)
  have hl {W : Prestack k} (f : W ⟶ localSystems X Z) (g : W ⟶ (picardPrestack X).deRham) :
      Prestack.prod.lift f g ≫ q = f ∧ Prestack.prod.lift f g ≫ p = g :=
    ⟨ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _)),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))⟩
  have hF : ∀ G : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      (p ≫ ClassicalPrestack.deRhamMap F) ≫ ClassicalPrestack.deRhamMap G =
        p ≫ ClassicalPrestack.deRhamMap (F.comp G) := fun G =>
    (Category.assoc _ _ _).trans (congrArg (p ≫ ·) (LanglandsTheory.deRhamMap_comp_eq F G))
  have h := hP.isTensorOf_familyValue q (p ≫ ClassicalPrestack.deRhamMap F)
  rw [hF, hF, hF] at h
  have hid (A : ClassicalPrestack k) :
      ClassicalPrestack.deRhamMap (BasedFunctor.id A.toBasedCategory) = 𝟙 A.deRham := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    ext d ⟨⟨x, a⟩, h⟩
    rfl
  have e₁ : familyValue q P (p ≫ ClassicalPrestack.deRhamMap (F.comp (picardSquareFst X))) = P := by
    have : Prestack.prod.lift q (p ≫ ClassicalPrestack.deRhamMap (F.comp (picardSquareFst X))) =
        𝟙 _ := by
      rw [show F.comp (picardSquareFst X) = BasedFunctor.id _ from
        ClassicalPrestack.prodLift_comp_fiberProductFst _ _, hid, Category.comp_id]
      exact LanglandsTheory.prestackProd_hom_ext ((hl _ _).1.trans (Category.id_comp _).symm)
        ((hl _ _).2.trans (Category.id_comp _).symm)
    rw [familyValue, this, Prestack.underlyingPullback_id]
    rfl
  have e₂ : familyValue q P (p ≫ ClassicalPrestack.deRhamMap (F.comp (picardSquareSnd X))) =
      (Prestack.underlyingPullback q).app (op ⦋0⦌) (valueAt N P) := by
    rw [show F.comp (picardSquareSnd X) = _ from
      ClassicalPrestack.prodLift_comp_fiberProductSnd _ _, comp_deRhamMap_groundFamily]
    refine Eq.trans ?_ (Prestack.underlyingPullback_underlyingPullback _ _ P).symm
    refine congrArg (fun f => (Prestack.underlyingPullback f).app (op ⦋0⦌) P)
      (LanglandsTheory.prestackProd_hom_ext ?_ ?_)
    · exact (hl _ _).1.trans ((Category.comp_id q).symm.trans
        ((congrArg (q ≫ ·) (hl _ _).1.symm).trans (Category.assoc _ _ _).symm))
    · exact (hl _ _).2.trans (((congrArg (· ≫ ClassicalPrestack.deRhamMap N)
        (hom_schemeDeRham_point_ext _ _)).trans (Category.assoc _ _ _)).trans
          ((congrArg (q ≫ ·) (hl _ _).2.symm).trans (Category.assoc _ _ _).symm))
  have e₃ : familyValue q P (p ≫ ClassicalPrestack.deRhamMap (F.comp (picardTensor X))) =
      (Prestack.underlyingPullback (Prestack.prod.map (𝟙 (localSystems X Z))
        (ClassicalPrestack.deRhamMap (translate N)))).app (op ⦋0⦌) P :=
    congrArg (fun f => (Prestack.underlyingPullback f).app (op ⦋0⦌) P)
      (congrArg (Prestack.prod.lift · _) (Category.comp_id q).symm)
  rw [e₁, e₂, e₃] at h
  exact h

end FurtherTheory.PicardTranslation

end
