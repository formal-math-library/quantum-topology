import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.LanglandsStatement.RankOne.PointBundleClass
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareHomotopy
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareTrivialFamily
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareWeights

/-!
# Poincaré bundles at the trivial line bundle

A Poincaré bundle is trivial at a trivial line bundle on `X`, since that is its own tensor square.
So if the line bundle `O(x)` of a rational point `x` is trivial, as on the affine line, then a
Poincaré bundle exists only for a trivial line bundle on the target.

## Main results

* `LanglandsStatement.HasPoincareLaws.familyClass_eq_one`: the value at a trivial line bundle.
* `LanglandsStatement.HasPoincareLaws.toSkeleton_eq_one`: a rational point with trivial `O(x)`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
open AlgebraicGeometry.Scheme.LineClass (along along_one mk_eq_one_iff)

namespace LanglandsStatement

open ClassicalLanglands RankOne

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A trivial line bundle over the ground ring has the class `1`. -/
theorem RankOne.pointBundleClass_eq_one {b : (picardPrestack X).obj}
    (h : (picardPrestack X).p.obj b = CommAlgCat.of k k)
    (e : Nonempty (bundleAt b ≅ SheafOfModules.unit _)) : pointBundleClass b h = 1 :=
  (congrArg (along _) (mk_eq_one_iff.2 e)).trans (along_one _)

/-- The tensor product of trivial line bundles is trivial. -/
theorem RankOne.pointBundleClass_tensor_eq_one
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (P : (picardSquare X).obj)
    (h : (picardSquare X).p.obj P = CommAlgCat.of k k)
    (h₁ : Nonempty (bundleAt ((picardSquareFst X).obj P) ≅ SheafOfModules.unit _))
    (h₂ : Nonempty (bundleAt ((picardSquareSnd X).obj P) ≅ SheafOfModules.unit _)) :
    pointBundleClass (m.obj P) ((m.w_obj P).trans h) = 1 := by
  obtain ⟨e⟩ := hm P
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  exact pointBundleClass_eq_one _ ⟨e ≪≫ Scheme.Modules.tensorMapIso
    ((Scheme.Modules.pullback _).mapIso e₁ ≪≫ Scheme.Modules.pullbackUnitIso _)
    ((Scheme.Modules.pullback _).mapIso e₂ ≪≫ Scheme.Modules.pullbackUnitIso _) ≪≫
      Scheme.Modules.tensorUnitIso _⟩

/-- The tensor square of a trivial line bundle is trivial. -/
theorem RankOne.pointBundleClass_square_eq_one
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    (h : Nonempty (bundleAt (F.obj (groundObject k)) ≅ SheafOfModules.unit _)) :
    pointBundleClass ((BasedFunctor.comp (ClassicalPrestack.prodLift F F) m).obj (groundObject k))
        ((BasedFunctor.comp (ClassicalPrestack.prodLift F F) m).w_obj _) = 1 :=
  pointBundleClass_tensor_eq_one hm ((ClassicalPrestack.prodLift F F).obj (groundObject k))
    (F.w_obj _) h h

section Maps

variable {A B C : ClassicalPrestack k} {W : Prestack k} (T : W ⟶ A.deRham)

/-- Maps given by morphisms of prestacks in groupoids, one after the other. -/
theorem comp_deRhamMap_comp (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    (T ≫ ClassicalPrestack.deRhamMap F) ≫ ClassicalPrestack.deRhamMap G =
      T ≫ ClassicalPrestack.deRhamMap (F.comp G) :=
  Category.assoc _ _ _

/-- The first component of a morphism to a product. -/
theorem comp_deRhamMap_fst (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : A.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    (T ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F G)) ≫
      ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _) =
        T ≫ ClassicalPrestack.deRhamMap F :=
  Category.assoc _ _ _

/-- The second component of a morphism to a product. -/
theorem comp_deRhamMap_snd (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : A.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    (T ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F G)) ≫
      ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _) =
        T ≫ ClassicalPrestack.deRhamMap G :=
  Category.assoc _ _ _

end Maps

/-- The first component of a morphism to the square of the Picard stack. -/
theorem comp_deRhamMap_picardSquareFst {A : ClassicalPrestack k} {W : Prestack k}
    (T : W ⟶ A.deRham) (F G : A.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    (T ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F G)) ≫
      ClassicalPrestack.deRhamMap (picardSquareFst X) = T ≫ ClassicalPrestack.deRhamMap F :=
  comp_deRhamMap_fst T F G

/-- The second component of a morphism to the square of the Picard stack. -/
theorem comp_deRhamMap_picardSquareSnd {A : ClassicalPrestack k} {W : Prestack k}
    (T : W ⟶ A.deRham) (F G : A.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    (T ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F G)) ≫
      ClassicalPrestack.deRhamMap (picardSquareSnd X) = T ≫ ClassicalPrestack.deRhamMap G :=
  comp_deRhamMap_snd T F G

variable [Algebra ℚ k] {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌} {W : Prestack k}

/-- **A Poincaré bundle is trivial at a trivial line bundle**, over every family of local systems.
-/
theorem HasPoincareLaws.familyClass_eq_one (hP : HasPoincareLaws L a m P) (hm : HasTensorValues m)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (c : W ⟶ localSystems X Z)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    (hF : Nonempty (bundleAt (F.obj (groundObject k)) ≅ SheafOfModules.unit _)) :
    familyClass hW c P ((Prestack.toPoint W ≫ BasePoint.baseSection k) ≫
      ClassicalPrestack.deRhamMap F) = 1 := by
  let T := Prestack.toPoint W ≫ BasePoint.baseSection k
  obtain ⟨α⟩ := nonempty_natTrans_of_pointBundleClass_eq _ F
    ((pointBundleClass_square_eq_one hm F hF).trans (pointBundleClass_eq_one (F.w_obj _) hF).symm)
  obtain ⟨i⟩ := nonempty_iso_familyValue_deRhamMap c P T α
  refine (congrArg (familyClass hW c P) (comp_deRhamMap_picardSquareSnd T F F)).symm.trans
    (hP.toSkeleton_familyValue_eq_one hW c _ ?_)
  refine ((congrArg (familyClass hW c P) (comp_deRhamMap_comp T _ m)).trans ?_).trans
    (congrArg (familyClass hW c P) (comp_deRhamMap_picardSquareFst T F F)).symm
  exact Quotient.sound ⟨(underlyingToColours
    (⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩ :
      SymmetricMonoidalInfinityCategory.{u + 1})).mapIso i⟩

/-- **A rational point with a trivial line bundle**: if `O(x)` is trivial for a rational point `x`,
a Poincaré bundle exists for the trivial line bundle alone. -/
theorem HasPoincareLaws.toSkeleton_eq_one (hP : HasPoincareLaws L a m P) (hm : HasTensorValues m)
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (x : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory)
    (hx : Nonempty (bundleAt (a.obj (x.obj (groundObject k))) ≅ SheafOfModules.unit _)) :
    toSkeleton (underlyingColour
      (C := ⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩) L) = 1 := by
  obtain ⟨c, hc⟩ := exists_constantFamily X Z
  let T := Prestack.toPoint Z ≫ BasePoint.baseSection k
  obtain ⟨j⟩ := hP.nonempty_iso_familyValue_constantFamily hc (𝟙 Z)
    (T ≫ ClassicalPrestack.deRhamMap x)
  refine (congrArg (fun φ => toSkeleton (underlyingColour
    (C := ⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩) (φ.app (op ⦋0⦌) L)))
      (Prestack.underlyingPullback_refl Z)).symm.trans (Eq.trans ?_
        (hP.familyClass_eq_one hm hZ (𝟙 Z ≫ c) (x.comp a) hx))
  refine Eq.trans ?_ (congrArg (familyClass hZ (𝟙 Z ≫ c) P) (comp_deRhamMap_comp T x a))
  exact Quotient.sound ⟨(underlyingToColours
    (⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩ :
      SymmetricMonoidalInfinityCategory.{u + 1})).mapIso j.symm⟩

end LanglandsStatement

end
