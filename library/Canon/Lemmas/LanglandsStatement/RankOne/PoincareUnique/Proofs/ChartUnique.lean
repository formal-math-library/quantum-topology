import Canon.Lemmas.ClassicalLanglands.Curve.GeometricallyConnected
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestackProduct
import Canon.Lemmas.LanglandsStatement.RankOne.GmCoordinates
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.DegreeChart
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.DegreePieces
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.FamilyValues
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.PairDetection
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.PairClasses

/-!
# Quotients of Poincaré bundles over a scheme times `pt/𝔾ₘ`

A line bundle on `(S × pt/𝔾ₘ) × Pic`, for a reduced scheme `S`, is trivial if it is trivial on the
map of the diagonal of the curve and multiplicative for tensor products.  On line bundles of degree
`d` it is a line bundle on `S × J × pt/𝔾ₘ × pt/𝔾ₘ`, for the scheme `J` of their classes, which is
detected by the bundle of a point of the curve.

## Main results

* `LanglandsSpectral.RankOne.eq_one_of_degreePieces_prod`: the parts of fixed degree.
* `LanglandsSpectral.RankOne.IsPoincareQuotient.eq_one_scheme_timesGm`: the bundle is trivial.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry SSet Simplicial
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack ClassicalLanglands
open AlgebraicGeometry.Scheme (LineClass)
open AlgebraicGeometry.Scheme.LineClass (along mk_eq_mk_iff along_along along_one)
open AlgebraicGeometry.Autoduality (pointIdealClass IsDegreeClass)
open LanglandsSpectral.RK1 (classifyingGm familyAtlas IsUniversal)
open LanglandsSpectral.CurveClasses (bundleMap bundlePoint)
open LanglandsStatement.RankOne (gmSpec degreePieceι)
open SatakeTheory.MainEquivalence (prodSecondMap)

noncomputable section

/-- **Inverse images** of a line bundle are classified by composites. -/
theorem LanglandsSpectral.CurveClasses.nonempty_comp_bundleMap_hom {k : CommRingCat.{u}}
    {W W' : Over (Spec k)} (f : W' ⟶ W) {N : W.left.Modules} (hN : N.IsInvertible) :
    Nonempty (bundleMap (hN.pullback f.left) ⟶ (schemeMap f).comp (bundleMap hN)) :=
  nonempty_ofElementsMap_hom (algSpec k).rightOp (classifyingStackGm (Spec k))
    (RK1.isGroupoid_classifyingGmPoints k) (Quiver.Hom.op f) (c := bundlePoint hN) (𝟙 _)
    ((Scheme.schemePoints k).map f) (fun p => Quiver.Hom.op p.2)
    (fun φ => congrArg Quiver.Hom.op φ.2) (fun p => Quiver.Hom.op p.2)
    (fun φ => congrArg Quiver.Hom.op φ.2) fun _ => rfl

namespace LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

section Schemes

variable {k : Type u} [Field k] {X S B : Over (Spec (CommRingCat.of k))}

/-- The multiplicative group is smooth. -/
theorem smooth_gmSpec : Smooth (gmSpec (CommRingCat.of k)).hom :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    (RingHom.smooth_algebraMap.2 (CoordinateSystem.smooth_laurent k))

/-- The product of a reduced scheme locally of finite type and a smooth one is reduced. -/
theorem isReduced_tensor_of_smooth (S X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsReduced S.left] [LocallyOfFiniteType S.hom] : IsReduced (S ⊗ X).left :=
  have := GeometricallyReduced.of_smooth X.hom
  have : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  inferInstanceAs (IsReduced (Limits.pullback S.hom X.hom))

/-- Pairs of morphisms followed by a map of the second component. -/
theorem schemeMap_lift_comp {G : ClassicalPrestack k}
    (β : (schemePrestack X).toBasedCategory ⥤ᵇ G.toBasedCategory) (s : B ⟶ S) (y : B ⟶ X) :
    (schemeMap (lift s y)).comp (prodLift (schemeMap (fst S X)) ((schemeMap (snd S X)).comp β)) =
      prodLift (schemeMap s) ((schemeMap y).comp β) := by
  change prodLift ((schemeMap (lift s y)).comp (schemeMap (fst S X)))
    (((schemeMap (lift s y)).comp (schemeMap (snd S X))).comp β) = _
  rw [← schemeMap_comp, ← schemeMap_comp, lift_fst, lift_snd]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- A smooth proper scheme represents the line bundles of degree `d`. -/
theorem exists_smooth_representableBy (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (d : ℤ) :
    ∃ J : Over (Spec (CommRingCat.of k)), Nonempty ((picardDegreeFunctor x d).RepresentableBy J) ∧
      IsProper J.hom ∧ Smooth J.hom := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨J, r, j, -, -, -, hsm⟩ := C.exists_picardScheme x (d := 0)
  let := jacobianGrpObj C x r
  obtain ⟨f, hf⟩ := C.exists_pointMap x r
  have : Smooth J.hom := SmoothOfRelativeDimension.smooth
    (n := (Picard.TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  exact ⟨J, ⟨r.ofIso (C.nonempty_picardDegreeFunctor_iso x 0 d).some⟩,
    (C.isProper_and_connectedSpace x f r
      (fun a b c c' hc hc' ↦ C.classAt_mul_eq_homEquiv x r a b c c' hc hc') hf).1, this⟩

/-- The ideal of a point of a curve has infinite order. -/
theorem eq_zero_of_pointIdealClass_zpow (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {n : ℤ}
    (h : pointIdealClass x ^ n = 1) : n = 0 := by
  have h₁ := (Autoduality.isDegreeClass_graphIdealClass x).zpow n
  have h₀ := (Autoduality.isDegreeClass_graphIdealClass x).zpow 0
  have e : Autoduality.graphIdealClass x ^ n = Autoduality.graphIdealClass x ^ (0 : ℤ) := by
    rw [zpow_zero, ← Autoduality.along_fst_pointIdealClass]
    exact (map_zpow (LineClass.pullback _) _ n).symm.trans ((congrArg _ h).trans (map_one _))
  rw [e] at h₁
  obtain ⟨L, hL, hL', hd⟩ := h₁
  have := HasFibreDegree.eq hL (IsLocalRing.closedPoint k) hd (h₀.hasFibreDegree hL')
  omega

end Schemes

variable {k : Type u} [Field k] [CharZero k] {X S J : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Classes of sheaves** on a product of prestacks in groupoids and on the product of their
extensions to animated algebras are the same. -/
theorem bijective_pullbackClass_pairs_id (T V : ClassicalPrestack k) :
    Function.Bijective (pullbackClass (toPrestackPairs (𝟙 T.toPrestack) V)) := by
  rw [show toPrestackPairs (𝟙 T.toPrestack) V = toPrestackProd T V by
    rw [toPrestackPairs, Category.comp_id, toPrestackProd]]
  exact bijective_pullbackClass_of_isLocalAlong fun W hW =>
    isLocalAlong_toPrestackProd (fun _ => inferInstance) hW.1

/-- **Classes on a product with the Picard stack** are determined on its parts of fixed degree. -/
theorem eq_one_of_degreePieces_prod [GeometricallyConnected X.hom] (T : ClassicalPrestack k)
    {c : SheafClasses (T.prod (picardPrestack X)).toPrestack}
    (h : ∀ n : ℤ, pullbackClass (toPrestackMap (prodSecondMap T (degreePieceι X n))) c = 1) :
    c = 1 := by
  have hb := bijective_pullbackClass_pairs_id T
  obtain ⟨c', rfl⟩ := (hb (picardPrestack X)).2 c
  rw [LanglandsStatement.RankOne.eq_of_degreePieces T.toPrestack (c := c') (c' := 1) fun n =>
    (hb _).1 ?_, map_one]
  rw [pullbackClass_pullbackClass, ← toPrestackMap_prodSecondMap_comp,
    ← pullbackClass_pullbackClass, h, map_one, map_one]

namespace IsPoincareQuotient

variable [IsAlgClosed k] [IsReduced S.left] [LocallyOfFiniteType S.hom] (hS : qcsSchemes k S)
  {c : SheafClasses (((schemePrestack S).prod (classifyingGm (CommRingCat.of k))).prod
    (picardPrestack X)).toPrestack} (hc : IsPoincareQuotient c)
include hS hc

/-- **The values at the bundle of a point are trivial**: on a scheme with maps `s`, `j`, `y` and `z`
to `S`, `J` and the curve, for the pair of `s` with the bundle at `y` and the family of `j` twisted
by the bundle at `z`. -/
theorem pairValue_chart_eq_one {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ}
    {r : (picardDegreeFunctor x d).RepresentableBy J} (hJ : qcsSchemes k J)
    {L : (X ⊗ J).left.LineBundle} (hL : IsUniversal r L) {N : X.left.Modules} (hN : N.IsInvertible)
    (hx : LineClass.mk N hN = pointIdealClass x)
    {q : ((schemePrestack J).prod (classifyingGm (CommRingCat.of k))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory}
    (hq : ∀ {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ J) {N : V.left.Modules}
      (hN : N.IsInvertible), Nonempty (BasedFunctor.comp (prodLift (schemeMap f) (bundleMap hN)) q ⟶
        familyAtlas (chartBundle L f hN)))
    {B : Over (Spec (CommRingCat.of k))} (s : B ⟶ S) (j : B ⟶ J) (y z : B ⟶ X) :
    pairValue c (prodLift (schemeMap s) ((schemeMap y).comp (bundleMap hN)))
      ((prodLift (schemeMap j) ((schemeMap z).comp (bundleMap hN))).comp q) = 1 := by
  let t := prodLift (schemeMap (fst S X)) ((schemeMap (snd S X)).comp (bundleMap hN))
  let X₀ : (qcsSchemes k).FullSubcategory := ⟨X, inferInstance, inferInstance⟩
  have hS' : qcsSchemes k (S ⊗ X) := ((⟨S, hS⟩ : (qcsSchemes k).FullSubcategory) ⊗ X₀).property
  have hJ' : qcsSchemes k (J ⊗ X) := ((⟨J, hJ⟩ : (qcsSchemes k).FullSubcategory) ⊗ X₀).property
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) _
  have := isReduced_tensor_of_smooth S X
  have : LocallyOfFiniteType (S ⊗ X).hom := by dsimp; infer_instance
  have hd : IsDegreeClass (along (X ◁ fst J X) (LineClass.mk L.1 L.2)) d :=
    IsDegreeClass.along ⟨_, _, rfl, hL.hasFibreDegree⟩ _
  have ht : along (sectionAlong x (J ⊗ X)) (along (X ◁ fst J X) (LineClass.mk L.1 L.2)) = 1 := by
    have e : sectionAlong x (J ⊗ X) ≫ X ◁ fst J X = fst J X ≫ sectionAlong x J :=
      Over.OverMorphism.ext (sectionAlong_naturality x _)
    rw [along_along, e, ← along_along]
    exact (congrArg (along (fst J X)) (mk_eq_mk_iff.2 hL.trivial_along)).trans (along_one _)
  let K := chartBundle L (fst J X) (hN.pullback (snd J X).left)
  have hK : LineClass.mk K.1 K.2 = along (X ◁ fst J X) (LineClass.mk L.1 L.2) *
      along (snd X (J ⊗ X)) (along (snd J X) (pointIdealClass x)) := by
    rw [← hx]
    rfl
  have h := pairValue_of_familyValue
    (hc.familyValue_eq_one t hS' hJ' x (snd J X) hd ht hK) (lift s y) (lift j z)
  have e : Nonempty (prodLift (schemeMap (fst J X)) (bundleMap (hN.pullback (snd J X).left)) ⟶
      prodLift (schemeMap (fst J X)) ((schemeMap (snd J X)).comp (bundleMap hN))) :=
    nonempty_hom_prodLift ⟨𝟙 _⟩ (CurveClasses.nonempty_comp_bundleMap_hom (snd J X) hN)
  rw [schemeMap_lift_comp, ← pairValue_congr c ⟨𝟙 _⟩ ⟨BasedCategory.whiskerLeft
    (schemeMap (lift j z)) (hq (fst J X) (hN.pullback (snd J X).left)).some⟩] at h
  rw [← schemeMap_lift_comp (bundleMap hN) j z, BasedFunctor.comp_assoc]
  exact (pairValue_congr c ⟨𝟙 _⟩ ⟨BasedCategory.whiskerLeft (schemeMap (lift j z))
    (BasedCategory.whiskerRight e.some q)⟩).symm.trans h

/-- **Quotients of Poincaré bundles are trivial** over a reduced scheme times `pt/𝔾ₘ`. -/
theorem eq_one_scheme_timesGm : c = 1 := by
  refine eq_one_of_degreePieces_prod _ fun d => ?_
  obtain ⟨x⟩ := nonempty_curvePoint X
  obtain ⟨J, ⟨r⟩, hJ, hJs⟩ := exists_smooth_representableBy x d
  obtain ⟨L, hL⟩ := RK1.exists_isUniversal r
  obtain ⟨q, ⟨g, hg⟩, hq⟩ := exists_degreeChart r hL
  obtain ⟨N, hN, hx⟩ := LineClass.mk_surjective (pointIdealClass x)
  obtain ⟨F, hF⟩ := exists_lift_chartPairs (nonempty_schemePair_fst S J)
    (nonempty_schemePair_snd S J) hg
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) _
  have := smooth_gmSpec (k := k)
  have := isReduced_tensor_of_smooth S J
  have : LocallyOfFiniteType (S ⊗ J).hom := by dsimp; infer_instance
  have := isReduced_tensor_of_smooth (S ⊗ J) X
  have : LocallyOfFiniteType ((S ⊗ J) ⊗ X).hom := by dsimp; infer_instance
  have := isReduced_tensor_of_smooth (S ⊗ J) (gmSpec (CommRingCat.of k))
  have := isReduced_tensor_of_smooth ((S ⊗ J) ⊗ X) (gmSpec (CommRingCat.of k))
  have key : pullbackClass
      (toPrestackMap (chartPairs (schemeMap (fst S J)) (schemeMap (snd S J)) q)) c = 1 := by
    have h := hc.pairValue_chart_eq_one hS ⟨inferInstance, inferInstance⟩ hL hN hx hq
      (B := ((S ⊗ J) ⊗ X) ⊗ X) ((fst _ _ ≫ fst _ _) ≫ fst _ _) ((fst _ _ ≫ fst _ _) ≫ snd _ _)
        (snd _ _) (fst _ _ ≫ snd _ _)
    obtain ⟨M, hM, rfl⟩ := hc.exists_isLineBundle
    rw [pullbackClass_sheafClass]
    refine eq_one_of_bundleMap_pair hN (fun n h => eq_zero_of_pointIdealClass_zpow x (hx ▸ h))
      (hM.pullback _) ?_
    rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass, ← toPrestackMap_comp,
      comp_chartPairs (schemeMap_comp _ _).symm (schemeMap_comp _ _).symm]
    exact h
  rw [← pullbackClass_toPrestackMap_congr hF, toPrestackMap_comp, ← pullbackClass_pullbackClass,
    key, map_one]

end IsPoincareQuotient

end LanglandsSpectral.RankOne

end
