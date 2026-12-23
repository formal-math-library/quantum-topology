import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.AlgClosedSections
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Multiplication
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeWeight
import Canon.Lemmas.LanglandsStatement.RankOne.LocalSystemsSplit
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The weight of a Poincaré bundle at every rigidified local system

Over an algebraically closed field every torsor of `pt/G` is trivial, so in the rigidification
splitting of the local systems of a commutative group the copy of `pt/G` over a rigidified local
system is evaluated by the identity at every rational point of the curve. Hence at every
rigidified local system the part of degree `d` of a Poincaré bundle pairs with the weight `d`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsStatement.exists_isEquivalenceOver_rigidified_prod_classifying_sections`
* `LanglandsStatement.HasPoincareLaws.exists_units_familyClass_of_forall_evalSection`
* `LanglandsStatement.HasPoincareLaws.exists_rigidified_prod_familyClass_eq_zpow`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open Opposite SSet DerivedGeometry InfinityCat InfinityCat.pathFibreProduct InfinityCat.Operators
noncomputable section

namespace LanglandsStatement

open ClassicalLanglands RankOne

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

section Splitting

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **Every rigidified local system evaluates trivially on its copy of the classifying stack**:
in the splitting of the local systems of a commutative group at a rational point, evaluation at
every section is, over each rigidified local system, homotopic to the identity. -/
theorem exists_isEquivalenceOver_rigidified_prod_classifying_sections
    (hη : IsClassifyingStack k H η) (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj,
      e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H) ∧
      ∃ Φ : Over.mk (pullback.snd
            (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
            Z.obj.hom ≫ Z.obj.hom) ⟶ (localSystems X Z).obj,
        IsEquivalenceOver (pullback.snd
            (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
            Z.obj.hom ≫ Z.obj.hom) (localSystems X Z).obj.hom Φ.left ∧
          AreNaturallyEquivalentOver Z.obj.hom
            (Φ.left ≫ (mappingFibration.evalSection (pointSection p) Z.obj).left)
            (pullback.snd
              (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
              Z.obj.hom) ∧
          ∀ (z : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
              pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
            (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj),
            AreNaturallyEquivalentOver Z.obj.hom
              (mappingFibration.sectionProd z ≫ Φ ≫ mappingFibration.evalSection σ Z.obj).left
              (𝟙 Z.obj.left) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨m, e, hm, he, -, hv⟩ := ClassicalPrestack.exists_shearMap_translation_classifying
    (isEquivalence_toAnimated k) (fun R => inferInstance)
    (fun R g h => @mul_comm (HopfAlgebra.Points k H R) _ g h) hη
    fun Y hY => isDerivedStack_mappingPrestack ⟨Y, hY⟩ Z hη.2.1
  obtain ⟨Φ, hΦ, hp, hsec⟩ := exists_isEquivalenceOver_rigidified_prod_translation Z p e m hm he
  refine ⟨e, hv.trans (congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)), Φ, hΦ, hp,
    fun z σ => ?_⟩
  have hq := SSet.leftFibrations.isCoCartesianFibration Z.property
  exact CatTransfer.areNaturallyEquivalentOver_trans hq (hsec z σ)
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (areNaturallyEquivalentOver_translation Z.property m
        (areNaturallyEquivalentOver_classifying_sections (isEquivalence_toAnimated k) hη _ e)) he)

end Splitting

variable [IsSmoothProjectiveCurve X.hom] {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- A family of local systems at a constant point of the curve is its value at the section. -/
theorem points_lift_toPoint_universalLocalSystem {W : Prestack k} (h : W ⟶ localSystems X Z)
    (x : Prestack.point k ⟶ schemeDeRham X) :
    Prestack.Hom.points (Prestack.prod.lift h (Prestack.toPoint W ≫ x) ≫
      (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z)) =
      (h.hom ≫ mappingFibration.evalSection x.hom Z.obj).left := by
  refine Eq.trans ?_ ((mappingFibration.comp_evalSection_left x.hom h.hom).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ (universalLocalSystem X Z).left) (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h.hom.left) (pullback.lift_fst _ _ _)).trans (Category.id_comp _))))).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

/-- **One weight on a family evaluated by one map**: if a family of local systems is evaluated at
every rational point of the curve by a map homotopic to `g`, at a line bundle of degree `d` a
Poincaré bundle has the class `(g^* L) ^ d`. -/
theorem HasPoincareLaws.exists_units_familyClass_of_forall_evalSection
    (hP : HasPoincareLaws L a m P) (ha : HasPointValues a) (hm : HasTensorValues m) {W : Prestack k}
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) {h : W ⟶ localSystems X Z} {g : W ⟶ Z}
    (hg : ∀ σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj,
      AreNaturallyEquivalentOver Z.obj.hom (h.hom ≫ mappingFibration.evalSection σ Z.obj).left
        (Prestack.Hom.points g))
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    {M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules}
    (hM : M.IsInvertible)
    (hF : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM) {d : ℤ}
    (hd : M.HasLineDegree
      (CartesianMonoidalCategory.snd X
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))).left d) :
    ∃ q : Units _, Units.val q = toSkeleton (underlyingColour
        (C := ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩)
        ((Prestack.underlyingPullback g).app (op ⦋0⦌) L)) ∧
      familyClass hW h P (constantMap W F) = Units.val (q ^ d) := by
  refine hP.exists_units_familyClass_eq_zpow ha hm hW h (fun x => ?_) F hM hF hd
  obtain ⟨e⟩ := hP.nonempty_iso_familyValue_abelJacobi h (Prestack.toPoint W ≫ x)
  have hx := hg x.hom
  rw [← points_lift_toPoint_universalLocalSystem] at hx
  obtain ⟨K, h₀, h₁, hK, -⟩ := hx.exists_invertibleTransformation
  obtain ⟨e'⟩ := Prestack.nonempty_iso_underlyingPullback_of_homotopy K
    (hK.trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj _))) h₀ h₁ L
  exact Quotient.sound ⟨(underlyingToColours
    (⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩ :
      SymmetricMonoidalInfinityCategory.{u + 1})).mapIso (e ≪≫ e')⟩

/-- **At every rigidified local system the weight is the degree.** In the splitting of the local
systems of the multiplicative group at a rational point, over each rigidified local system a
Poincaré bundle has, at a line bundle of degree `d`, the class `L ^ d`. -/
theorem HasPoincareLaws.exists_rigidified_prod_familyClass_eq_zpow
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (hP : HasPoincareLaws L a m P) (ha : HasPointValues a) (hm : HasTensorValues m)
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z)) :
    ∃ e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj,
      ∃ Φ : Over.mk (pullback.snd
            (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
            Z.obj.hom ≫ Z.obj.hom) ⟶ (localSystems X Z).obj,
        IsEquivalenceOver (pullback.snd
            (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
            Z.obj.hom ≫ Z.obj.hom) (localSystems X Z).obj.hom Φ.left ∧
          AreNaturallyEquivalentOver Z.obj.hom
            (Φ.left ≫ (mappingFibration.evalSection (pointSection p) Z.obj).left)
            (pullback.snd
              (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
              Z.obj.hom) ∧
          ∀ (z : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
              pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
            (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
              (picardPrestack X).toBasedCategory)
            {M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules}
            (hM : M.IsInvertible),
            pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM →
            ∀ d : ℤ, M.HasLineDegree (CartesianMonoidalCategory.snd X
              ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))).left d →
            ∃ q : Units _, Units.val q = toSkeleton (underlyingColour
                (C := ⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩) L) ∧
              familyClass hZ (ObjectProperty.homMk (mappingFibration.sectionProd z ≫ Φ)) P
                (constantMap Z F) = Units.val (q ^ d) := by
  obtain ⟨e, -, Φ, hΦ, hp, hsec⟩ :=
    exists_isEquivalenceOver_rigidified_prod_classifying_sections hη p
  refine ⟨e, Φ, hΦ, hp, fun z F {M} hM hF d hd => ?_⟩
  obtain ⟨q, hq, hq'⟩ := hP.exists_units_familyClass_of_forall_evalSection ha hm hZ
    (h := ObjectProperty.homMk (mappingFibration.sectionProd z ≫ Φ)) (g := 𝟙 Z)
    (fun σ => hsec z σ) F hM hF hd
  refine ⟨q, hq.trans ?_, hq'⟩
  rw [Prestack.underlyingPullback_id]
  rfl

end LanglandsStatement

end
