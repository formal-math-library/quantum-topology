import Canon.Lemmas.AdditionalLemmas.EigenLineBundle
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeWeight

/-!
# What the clauses of a Poincaré bundle determine

For two Abel–Jacobi maps and two tensor product maps on a smooth projective curve, Poincaré
bundles of one sheaf have isomorphic values at every line bundle on the curve, over every family
of local systems.  Their restriction at a local system is multiplicative along the tensor product
and restricts to that local system along the Abel–Jacobi map.  A universal bundle determines its
sheaf once the de Rham prestack has a point.

## Main results

* `LanglandsTheory.Poincare.nonempty_iso_familyValue_constantMap`
* `LanglandsTheory.Poincare.isTensorOf_restriction`
* `LanglandsTheory.Poincare.exists_isEigenLineBundle_multiplicative`
* `LanglandsTheory.Poincare.nonempty_iso_of_universalBundle`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
open ClassicalLanglands LanglandsStatement LanglandsStatement.RankOne
open AlgebraicGeometry.Scheme.LineClass (along along_along along_mul)

noncomputable section

namespace LanglandsTheory.Poincare

section Maps

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {a a' : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- At a point of the curve an Abel–Jacobi map has the inverse class to the ideal of the point. -/
theorem exists_pointBundleClass_mul_graphIdealClass (b : (schemePrestack X).obj)
    (h : (schemePrestack X).p.obj b = CommAlgCat.of k k) :
    ∃ y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ X,
      ∀ a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
        HasPointValues a →
          pointBundleClass (a.obj b) ((a.w_obj b).trans h) * Autoduality.graphIdealClass y = 1 := by
  obtain ⟨R, y⟩ := b
  obtain rfl : R = CommAlgCat.of k k := h
  refine ⟨y, fun a ha => ?_⟩
  let φ := (algSpec (CommRingCat.of k)).map
    (eqToHom ((a.w_obj (Functor.elementsMk _ (CommAlgCat.of k k) y)).trans rfl)).op
  let z : (algSpec (CommRingCat.of k)).obj (op ((picardPrestack X).p.obj
      (a.obj (Functor.elementsMk _ (CommAlgCat.of k k) y)))) ⟶ X :=
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
      (eqToHom (a.w_obj (Functor.elementsMk _ (CommAlgCat.of k k) y)).symm) y
  have hz : φ ≫ z = y := map_eqToHom_comp_map_eqToHom rfl _ _
  obtain ⟨e⟩ := ha (Functor.elementsMk _ (CommAlgCat.of k k) y)
  have h₁ : Scheme.LineClass.mk (bundleAt (a.obj (Functor.elementsMk _ (CommAlgCat.of k k) y)))
      ((a.obj (Functor.elementsMk _ (CommAlgCat.of k k) y) :
        Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property) *
      Autoduality.graphIdealClass z = 1 := Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩
  refine Eq.trans ?_ ((map_mul (Scheme.LineClass.pullback _) _ _).symm.trans
    ((congrArg (along (X ◁ φ)) h₁).trans (map_one _)))
  exact congrArg (_ * ·) ((congrArg Autoduality.graphIdealClass hz).symm.trans
    (Autoduality.along_graphIdealClass φ z).symm)

/-- Two Abel–Jacobi maps agree on the points of the curve. -/
theorem pointBundleClass_comp_eq (ha : HasPointValues a) (ha' : HasPointValues a')
    (Y : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory) :
    pointBundleClass ((Y.comp a).obj (groundObject k)) ((Y.comp a).w_obj _) =
      pointBundleClass ((Y.comp a').obj (groundObject k)) ((Y.comp a').w_obj _) := by
  obtain ⟨y, hy⟩ := exists_pointBundleClass_mul_graphIdealClass (Y.obj (groundObject k))
    (Y.w_obj _)
  exact left_inv_eq_right_inv (hy a ha) ((mul_comm _ _).trans (hy a' ha'))

end Maps

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a a' : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m m' : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P P' : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}

/-- The classes of a Poincaré bundle at constant families multiply. -/
theorem familyClass_constantMap_mul (hP : HasPoincareLaws L a m P) {W : Prestack k}
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (F G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) :
    familyClass hW h P (constantMap W ((ClassicalPrestack.prodLift F G).comp m)) =
      familyClass hW h P (constantMap W F) * familyClass hW h P (constantMap W G) := by
  refine (congrArg (familyClass hW h P) (constantMap_comp W _ m)).trans
    ((hP.toSkeleton_familyValue_mul hW h _).trans ?_)
  exact congrArg₂ (· * ·) (congrArg (familyClass hW h P) (constantMap_prodLift_fst W F G))
    (congrArg (familyClass hW h P) (constantMap_prodLift_snd W F G))

/-- At the image of a point of the curve a Poincaré bundle has the class of the universal one. -/
theorem familyClass_constantMap_abelJacobi (hP : HasPoincareLaws L a m P) {W : Prestack k}
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (Y : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory) :
    familyClass hW h P (constantMap W (Y.comp a)) = toSkeleton (underlyingColour
      (C := ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩)
      ((Prestack.underlyingPullback (Prestack.prod.lift h (constantMap W Y : W ⟶ schemeDeRham X) ≫
        (ObjectProperty.homMk (universalLocalSystem X Z) :
          Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z))).app (op ⦋0⦌) L)) := by
  obtain ⟨e⟩ := hP.nonempty_iso_familyValue_abelJacobi h (constantMap W Y : W ⟶ schemeDeRham X)
  exact (congrArg (familyClass hW h P) (constantMap_comp W Y a)).trans
    (Quotient.sound ⟨(underlyingToColours (⟨(Prestack.QCohTensor W : SSet.{u + 1}),
      Prestack.qcohProj W, hW⟩ : SymmetricMonoidalInfinityCategory.{u + 1})).mapIso e⟩)

/-- **The clauses fix a Poincaré bundle at every line bundle on the curve**: whichever
Abel–Jacobi map and tensor product map are used, two of them have isomorphic values there over
every family of local systems. -/
theorem nonempty_iso_familyValue_constantMap [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (hP : HasPoincareLaws L a m P) (hP' : HasPoincareLaws L a' m' P')
    (ha : HasPointValues a) (ha' : HasPointValues a') (hm : HasTensorValues m)
    (hm' : HasTensorValues m') {W : Prestack k} (h : W ⟶ localSystems X Z)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) :
    Nonempty (hoObj (familyValue h P (constantMap W F)) ≅
      hoObj (familyValue h P' (constantMap W F))) := by
  have := quasicategory_dgAlgebra k
  have hW := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩
  let v (Q : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌) (hQ : Prestack.IsLineBundle _ Q)
      (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory) :=
    ((hQ.pullback (Prestack.prod.lift h (constantMap W F))).isUnit_toSkeleton hW).unit
  obtain ⟨M, hM, hFM⟩ := Scheme.LineClass.mk_surjective
    (pointBundleClass (F.obj (groundObject k)) (F.w_obj _))
  obtain ⟨D⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨ev, hev, -⟩ := exists_hasLineDegree_iff D
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).hom
  have hmul : ∀ G G', v P hP.1 ((ClassicalPrestack.prodLift G G').comp m) /
      v P' hP'.1 ((ClassicalPrestack.prodLift G G').comp m) =
      v P hP.1 G / v P' hP'.1 G * (v P hP.1 G' / v P' hP'.1 G') := fun G G' => by
    rw [show v P hP.1 ((ClassicalPrestack.prodLift G G').comp m) =
        v P hP.1 G * v P hP.1 G' from Units.ext (familyClass_constantMap_mul hP hW h G G'),
      show v P' hP'.1 ((ClassicalPrestack.prodLift G G').comp m) =
        v P' hP'.1 G * v P' hP'.1 G' from Units.ext ((familyClass_constantMap_congr hW h _ _
          ((pointBundleClass_prodLift hm G G').trans (pointBundleClass_prodLift hm' G G').symm)).trans
          (familyClass_constantMap_mul hP' hW h G G')),
      mul_div_mul_comm]
  have hpt : ∀ Y : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory, v P hP.1 (Y.comp a) / v P' hP'.1 (Y.comp a) = 1 :=
    fun Y => div_eq_one.2 (Units.ext ((familyClass_constantMap_abelJacobi hP hW h Y).trans
      ((familyClass_constantMap_congr hW h _ _ (pointBundleClass_comp_eq ha ha' Y)).trans
        (familyClass_constantMap_abelJacobi hP' hW h Y)).symm))
  obtain ⟨g, hg, hvF⟩ := value_eq_zpow ha hm (fun G => v P hP.1 G / v P' hP'.1 G)
    (fun G => Group.isUnit _)
    (fun G G' e => congrArg₂ (· / ·) (Units.ext (familyClass_constantMap_congr hW h _ _ e))
      (Units.ext (familyClass_constantMap_congr hW h _ _ e)))
    hmul hpt F hM hFM.symm ((hev ⟨M, hM⟩ (ev ⟨M, hM⟩)).2 rfl)
  rw [show g = 1 from Units.ext hg, one_zpow, Units.val_one] at hvF
  have := isEquivalence_underlyingToColours (C := C)
  obtain ⟨i⟩ := Quotient.exact (congrArg Units.val (div_eq_one.1 hvF))
  exact ⟨(underlyingToColours C).preimageIso i⟩

/-- The restriction of a sheaf on `LS × Pic_dR` at a point commutes with pullback along a map to
the Picard stack. -/
theorem pullback_familyValue_id (σ : Prestack.point k ⟶ localSystems X Z) {W : Prestack k}
    (f : W ⟶ (picardPrestack X).deRham)
    (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌) :
    (Prestack.underlyingPullback f).app (op ⦋0⦌)
        (familyValue (Prestack.toPoint (picardPrestack X).deRham ≫ σ) P (𝟙 _)) =
      familyValue (Prestack.toPoint W ≫ σ) P f := by
  refine (Prestack.underlyingPullback_underlyingPullback _ _ P).trans (congrArg
    (fun t => (Prestack.underlyingPullback t).app (op ⦋0⦌) P) ?_)
  rw [Prestack.prod.slice_comm σ f, Prestack.prod.lift_map, Category.comp_id, Category.id_comp]

/-- **The eigen law**: at a point `σ` the restriction of a Poincaré bundle pulls back along the
tensor product of line bundles to the tensor product of its pullbacks along the two factors. -/
theorem isTensorOf_restriction (hP : HasPoincareLaws L a m P)
    (σ : Prestack.point k ⟶ localSystems X Z) :
    let d := familyValue (Prestack.toPoint (picardPrestack X).deRham ≫ σ) P (𝟙 _)
    let pullAlong (F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :=
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)).app (op ⦋0⦌) d).1
    IsTensorOf (Prestack.qcohProj (picardSquare X).deRham)
      ![pullAlong (picardSquareFst X), pullAlong (picardSquareSnd X)] (pullAlong m) := by
  intro d pullAlong
  have e : ∀ F, pullAlong F =
      (familyValue (Prestack.toPoint (picardSquare X).deRham ≫ σ) P
        (𝟙 _ ≫ ClassicalPrestack.deRhamMap F)).1 := fun F => congrArg Subtype.val
    ((pullback_familyValue_id σ (ClassicalPrestack.deRhamMap F) P).trans
      (congrArg (familyValue _ P) (Category.id_comp _).symm))
  rw [e, e, e]
  exact hP.isTensorOf_familyValue (Prestack.toPoint (picardSquare X).deRham ≫ σ) (𝟙 _)

/-- **Every local system has a multiplicative eigen line bundle**, given a Poincaré bundle. -/
theorem exists_isEigenLineBundle_multiplicative (hP : HasPoincareLaws L a m P)
    (σ : Prestack.point k ⟶ localSystems X Z) :
    ∃ d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌,
      IsEigenLineBundle L a m σ d ∧
      let pullAlong (F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :=
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)).app (op ⦋0⦌) d).1
      IsTensorOf (Prestack.qcohProj (picardSquare X).deRham)
        ![pullAlong (picardSquareFst X), pullAlong (picardSquareSnd X)] (pullAlong m) := by
  obtain ⟨i⟩ := hP.2.1
  refine ⟨(Prestack.underlyingPullback (Prestack.prod.lift
    (Prestack.toPoint (picardPrestack X).deRham ≫ σ)
      (𝟙 (picardPrestack X).deRham))).app (op ⦋0⦌) P, ?_, isTensorOf_restriction hP σ⟩
  exact ⟨hP.1.pullback _, Prestack.nonempty_iso_pullback_of_square
    (Prestack.prod.slice_comm σ (ClassicalPrestack.deRhamMap a)) (Iso.refl _) i,
    AdditionalLemmas.isTensorOf_pointTwist hP σ (Iso.refl _)⟩

/-- **On trivial local systems the universal bundle is the sheaf itself**: some family of local
systems over `Z` pulls the universal bundle at every point back to `L`. -/
theorem exists_family_pullback_universalBundle :
    ∃ c : Z ⟶ localSystems X Z, ∀ (M : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
      (x : Prestack.point k ⟶ schemeDeRham X),
      (Prestack.underlyingPullback (Prestack.prod.lift c (Prestack.toPoint Z ≫ x))).app (op ⦋0⦌)
        (universalBundle (X := X) M) = M := by
  obtain ⟨c, hc⟩ := exists_constantFamily X Z
  refine ⟨c, fun M x => ?_⟩
  rw [universalBundle, Prestack.underlyingPullback_underlyingPullback]
  have h := hc (𝟙 Z) (Prestack.toPoint Z ≫ x)
  rw [Category.id_comp] at h
  rw [h, Prestack.underlyingPullback_id]
  rfl

/-- **A universal bundle determines its sheaf**, once there is a point of the curve. -/
theorem nonempty_iso_of_universalBundle (x : Prestack.point k ⟶ schemeDeRham X)
    {L' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : Nonempty (hoObj (universalBundle (X := X) L) ≅ hoObj (universalBundle (X := X) L'))) :
    Nonempty (hoObj L ≅ hoObj L') := by
  obtain ⟨c, hc⟩ := exists_family_pullback_universalBundle (X := X) (Z := Z)
  have h' := Prestack.ZeroOnPoint.map_iso
    (Prestack.underlyingPullback (Prestack.prod.lift c (Prestack.toPoint Z ≫ x))) h
  rwa [hc, hc] at h'

end LanglandsTheory.Poincare

end
