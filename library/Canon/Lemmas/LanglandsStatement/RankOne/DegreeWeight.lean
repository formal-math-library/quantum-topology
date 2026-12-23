import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareHomotopy
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareTrivialFamily
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareWeights
import Canon.Lemmas.LanglandsStatement.RankOne.PointBundleMaps

/-!
# The classes of a Poincaré bundle at line bundles of a given degree

If on a family of local systems a Poincaré bundle has one class at all constant points of the
curve, then at a line bundle of degree `d` it has the `d`-th power of that class.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsStatement.HasPoincareLaws.exists_units_familyClass_eq_zpow`.
* `LanglandsStatement.HasPoincareLaws.exists_units_familyClass_constantFamily`: on trivial local
  systems it is `L ^ d`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {A B C : ClassicalPrestack k}
  (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (G : A.toBasedCategory ⥤ᵇ C.toBasedCategory)

/-- The first component of a morphism to a product. -/
theorem prodLift_comp_fiberProductFst :
    BasedFunctor.comp (prodLift F G) (fiberProductFst _ _) = F :=
  rfl

/-- The second component of a morphism to a product. -/
theorem prodLift_comp_fiberProductSnd :
    BasedFunctor.comp (prodLift F G) (fiberProductSnd _ _) = G :=
  rfl

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

open ClassicalLanglands RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  {W : Prestack k}

/-- The constant family at a map of `Spec k` to a prestack in groupoids. -/
abbrev constantMap (W : Prestack k) {Y : ClassicalPrestack k}
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      Y.toBasedCategory) : W ⟶ Y.deRham :=
  (Prestack.toPoint W ≫ BasePoint.baseSection k) ≫ ClassicalPrestack.deRhamMap F

omit [IsAlgClosed k] [CharZero k] in
/-- The constant family at a composite. -/
theorem constantMap_comp (W : Prestack k) {Y Y' : ClassicalPrestack k}
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      Y.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory) :
    constantMap W (F.comp G) = constantMap W F ≫ ClassicalPrestack.deRhamMap G :=
  (congrArg ((Prestack.toPoint W ≫ BasePoint.baseSection k) ≫ ·)
    (show ClassicalPrestack.deRhamMap (F.comp G) =
      ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G from rfl)).trans
    (Category.assoc _ _ _).symm

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- The first factor of the constant family at a pair. -/
theorem constantMap_prodLift_fst (W : Prestack k)
    (F G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) :
    constantMap W (ClassicalPrestack.prodLift F G) ≫
      ClassicalPrestack.deRhamMap (picardSquareFst X) = constantMap W F :=
  (constantMap_comp W _ _).symm.trans (congrArg (constantMap W)
    (ClassicalPrestack.prodLift_comp_fiberProductFst F G))

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- The second factor of the constant family at a pair. -/
theorem constantMap_prodLift_snd (W : Prestack k)
    (F G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) :
    constantMap W (ClassicalPrestack.prodLift F G) ≫
      ClassicalPrestack.deRhamMap (picardSquareSnd X) = constantMap W G :=
  (constantMap_comp W _ _).symm.trans (congrArg (constantMap W)
    (ClassicalPrestack.prodLift_comp_fiberProductSnd F G))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The class at a constant family depends on the class of the line bundle alone. -/
theorem familyClass_constantMap_congr (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
    (h : W ⟶ localSystems X Z)
    (F G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    (e : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) =
      pointBundleClass (G.obj (groundObject k)) (G.w_obj _)) :
    familyClass hW h P (constantMap W F) = familyClass hW h P (constantMap W G) := by
  obtain ⟨α⟩ := nonempty_natTrans_of_pointBundleClass_eq F G e
  obtain ⟨i⟩ := nonempty_iso_familyValue_deRhamMap h P
    (Prestack.toPoint W ≫ BasePoint.baseSection k) α
  exact Quotient.sound ⟨(underlyingToColours
    (⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩ :
      SymmetricMonoidalInfinityCategory.{u + 1})).mapIso i⟩

/-- **The class at a line bundle of degree `d` is the `d`-th power of the class at the points**:
if a Poincaré bundle has the class `g` at the images of all constant points of the curve in a
family of local systems, at a line bundle of degree `d` it has the class `g ^ d`. -/
theorem HasPoincareLaws.exists_units_familyClass_eq_zpow (hP : HasPoincareLaws L a m P)
    (ha : HasPointValues a) (hm : HasTensorValues m)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z) {c}
    (hc : ∀ x : Prestack.point k ⟶ schemeDeRham X,
      familyClass hW h P ((Prestack.toPoint W ≫ x) ≫ ClassicalPrestack.deRhamMap a) = c)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    {M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules}
    (hM : M.IsInvertible)
    (hF : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM) {d : ℤ}
    (hd : M.HasLineDegree
      (snd X ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))).left d) :
    ∃ g : Units _, Units.val g = c ∧ familyClass hW h P (constantMap W F) = Units.val (g ^ d) := by
  refine value_eq_zpow ha hm (fun F => familyClass hW h P (constantMap W F))
    (fun F => (hP.1.pullback (Prestack.prod.lift h (constantMap W F))).isUnit_toSkeleton hW)
    (familyClass_constantMap_congr hW h) (fun F G => ?_) (fun Y => ?_) F hM hF hd
  · refine (congrArg (familyClass hW h P) (constantMap_comp W _ m)).trans ?_
    refine (hP.toSkeleton_familyValue_mul hW h _).trans (congrArg₂ (· * ·) ?_ ?_)
    · exact congrArg (familyClass hW h P) (constantMap_prodLift_fst W F G)
    · exact congrArg (familyClass hW h P) (constantMap_prodLift_snd W F G)
  · exact (congrArg (familyClass hW h P) ((constantMap_comp W Y a).trans
      (congrArg (· ≫ ClassicalPrestack.deRhamMap a) (Category.assoc _ _ _)))).trans (hc _)

/-- **On the trivial local systems the class at a line bundle of degree `d` is `L ^ d`**: so the
part of degree `d` of the Picard stack pairs with the weight `d` alone. -/
theorem HasPoincareLaws.exists_units_familyClass_constantFamily (hP : HasPoincareLaws L a m P)
    (ha : HasPointValues a) (hm : HasTensorValues m)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) {c : Z ⟶ localSystems X Z}
    (hc : ∀ {W : Prestack k} (g : W ⟶ Z) (x : W ⟶ schemeDeRham X),
      Prestack.prod.lift (g ≫ c) x ≫ (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z) = g)
    (g : W ⟶ Z)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    {M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules}
    (hM : M.IsInvertible)
    (hF : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM) {d : ℤ}
    (hd : HasFibreDegree M d) :
    ∃ q : Units _, Units.val q = toSkeleton (underlyingColour
        (C := ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩)
        ((Prestack.underlyingPullback g).app (op ⦋0⦌) L)) ∧
      familyClass hW (g ≫ c) P (constantMap W F) = Units.val (q ^ d) := by
  refine hP.exists_units_familyClass_eq_zpow ha hm hW (g ≫ c) (fun x => ?_) F hM hF ?_
  · obtain ⟨e⟩ := hP.nonempty_iso_familyValue_constantFamily hc g (Prestack.toPoint W ≫ x)
    exact Quotient.sound ⟨(underlyingToColours
      (⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩ :
        SymmetricMonoidalInfinityCategory.{u + 1})).mapIso e⟩
  · refine (hd k ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).hom
      (𝟙 _)).of_iso ?_
    exact (Scheme.Modules.pullbackCongr
      (congrArg CommaMorphism.left (MonoidalCategory.whiskerLeft_id X _))).app M ≪≫
        (Scheme.Modules.pullbackId _).app M

end LanglandsStatement

end
