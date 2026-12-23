import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitConnected
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedEnds
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedConnected

/-!
# Connected rigidified glued families over split extensions

Rigidified glued families on the projective line are contractible over discrete algebras, while
the rigidified families on one affine line are not even connected there.  So over `T ⊕ N[n]` the
two families on the lines of a rigidified glued one lie in the component of the constant family as
soon as the rigidified families on the lines are local along the square and have connected loops
at the constant one over `T ⊕ N[n + 1]`.  With the loops on the overlap the rigidified glued
families are then connected.

## Main results

* `LanglandsStatement.ProjectiveLine.subsingleton_range_mapπ₀_ends`
* `LanglandsStatement.ProjectiveLine.π₀_mk_ends_eq`
* `LanglandsStatement.ProjectiveLine.subsingleton_π₀_glued_squareZeroShift`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open InfinityCat.mappingFibration (sectionFibrePoint constantsRigidSection constantsSection
  constantFamilyPoint)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj)

omit [Algebra ℚ k] in
/-- The trivial torsor has a family of automorphisms over all animated algebras. -/
theorem exists_section_slice_torsorVertex (hk : IsStronglyInitial
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) :
    Nonempty (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)) := by
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono (rlp_slice_torsorVertex H η Z.property hk)
    (⊥ : (animatedAlgebras k : SSet.{u + 1}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (𝟙 _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨Over.homMk l hl⟩

variable {U : Over (Spec (CommRingCat.of k))} (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U)

omit [Algebra ℚ k] in
/-- The families rigidified by the trivial torsor form a left fibration. -/
theorem leftFibrations_rigidified :
    leftFibrations (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj)
      (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)).hom := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
  exact pathFibreProduct.leftFibrations_hom _ _ (mappingFibration.leftFibrations_hom Z.property)
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _)
      Z.property) Z.property

end LanglandsStatement

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj)
  (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
    Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))

omit [Algebra ℚ k] in
/-- The constant families on both lines glue to rigidified glued families. -/
theorem exists_constantsGluedSection :
    ∃ c : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (pathFibreProduct
        (pathFibreProduct.fst
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
          mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)),
      c ≫ pathFibreProduct.fst _ _ ≫ pathFibreProduct.fst _ _ =
          constantsSection (schemeDeRham (chartLine k)).obj
            (τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
                Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ∧
        c ≫ pathFibreProduct.fst _ _ ≫ pathFibreProduct.snd _ _ =
          constantsSection (schemeDeRham (chartLine k)).obj
            (τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
                Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) := by
  let g := τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)
  let cU := constantsSection (schemeDeRham (chartLine k)).obj g
  let a := mappingFibration.precomp
    (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj
  let b := mappingFibration.precomp
    (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj
  let cP := pathFibreProduct.lift (f := a) (g := b) cU cU
    ((mappingFibration.constantsSection_precomp g _).trans
      (mappingFibration.constantsSection_precomp g _).symm)
  have h₁ : cP ≫ pathFibreProduct.fst a b = cU :=
    Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ _).1
  have h₂ : cP ≫ pathFibreProduct.snd a b = cU :=
    Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ _).2.1
  refine ⟨pathFibreProduct.lift cP τ ?_, ?_, ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
      (mappingFibration.constantsSection_evalSection g _)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ _).1))).trans h₁
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ _).1))).trans h₂

omit [Algebra ℚ k] in
/-- Where the families on the lines of rigidified glued families have one component, it is that
of the constant family. -/
theorem π₀_mk_ends_eq (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (h : (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst _ _ : (pathFibreProduct
            (pathFibreProduct.fst
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
              mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
            (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶ _) ≫
          pathFibreProduct.fst _ _) s))).Subsingleton ∧
      (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst _ _ : (pathFibreProduct
            (pathFibreProduct.fst
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
              mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
            (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶ _) ≫
          pathFibreProduct.snd _ _) s))).Subsingleton)
    (y : (pullback (pathFibreProduct
        (pathFibreProduct.fst
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
          mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)).hom
      (SSet.const (X := Δ[0]) s)) _⦋0⦌) :
    SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _ ≫ pathFibreProduct.fst _ _) s).app _ y) =
        SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := (schemeDeRham (chartLine k)).obj)
          (τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) s)) ∧
      SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _ ≫ pathFibreProduct.snd _ _) s).app _ y) =
        SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := (schemeDeRham (chartLine k)).obj)
          (τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) s)) := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_constantsGluedSection η τ
  let x := SSet.π₀.mk (SSet.yonedaEquiv (sectionFibrePoint c s))
  constructor
  · refine (h.1 ⟨SSet.π₀.mk y, rfl⟩ ⟨x, rfl⟩).trans ?_
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, mappingFibration.sectionFibrePoint_comp, hc₁,
      mappingFibration.sectionFibrePoint_constantsSection]
  · refine (h.2 ⟨SSet.π₀.mk y, rfl⟩ ⟨x, rfl⟩).trans ?_
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, mappingFibration.sectionFibrePoint_comp, hc₂,
      mappingFibration.sectionFibrePoint_constantsSection]

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

/-- **The families on the lines of rigidified glued families over `T ⊕ N[n]`** have one
component each, from the loops at the rigidified constant families over `T ⊕ N[n + 1]`. -/
theorem subsingleton_range_mapπ₀_ends (n : ℕ)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (hs : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k,
      SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N n).squareCone)
        (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)))
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) B)))
    (hU : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k,
      Subsingleton (SSet.π₀ (HigherCat.hoPullback
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
          (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
          (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))))) :
    (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst _ _ : (pathFibreProduct
            (pathFibreProduct.fst
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
              mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
            (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶ _) ≫
          pathFibreProduct.fst _ _)
        (resolvedPoint (squareZeroShift k T N n))))).Subsingleton ∧
      (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst _ _ : (pathFibreProduct
            (pathFibreProduct.fst
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
              mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
            (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶ _) ≫
          pathFibreProduct.snd _ _)
        (resolvedPoint (squareZeroShift k T N n))))).Subsingleton := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨q, hq⟩ := exists_comp_pullback_fst_eq_chartLineOne k
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj :=
    (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)
  have hS : leftFibrations (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom := by
    have := Z.property.innerFibration
    have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _)
      Z.property
  have hM : ∀ M : Over (animatedAlgebras k : SSet.{u + 1}),
      leftFibrations (mappingFibration M Z.obj).hom := fun M =>
    mappingFibration.leftFibrations_hom Z.property
  have hY : leftFibrations (pathFibreProduct
      (pathFibreProduct.fst
        (mappingFibration.precomp
          (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
        (mappingFibration.precomp
          (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
        mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
      (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)).hom :=
    pathFibreProduct.leftFibrations_hom _ _
      (pathFibreProduct.leftFibrations_hom _ _ (hM _) (hM _) (hM _)) hS Z.property
  obtain ⟨c, hc₁, hc₂⟩ := exists_constantsGluedSection η τ
  have key : ∀ (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k)
      (i : (pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶
          mappingFibration (schemeDeRham (chartLine k)).obj Z.obj)
      (r : (pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶
        pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) π),
      r ≫ pathFibreProduct.fst _ _ = i →
      c ≫ i = constantsSection (schemeDeRham (chartLine k)).obj (τ ≫ π) →
      (Set.range (SSet.mapπ₀ (overFibreMap i
        (resolvedPoint (squareZeroShift k T N n))))).Subsingleton := by
    intro p i r hr hi
    let s := resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))
    have : Subsingleton (SSet.π₀ (pullback (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom
        (SSet.const (X := Δ[0]) s))) :=
      SSet.subsingleton_π₀_fibre_of_rlp (rlp_slice_torsorVertex H η Z.property hk) s
    have := InfinityCat.kanComplex_fibre_of_leftFibration (leftFibrations_rigidified η p) s
    have hrange := DerivedGeometry.subsingleton_range_mapπ₀_squareZeroShift T N
      (leftFibrations_rigidified η p) hY n (hs p) hd r c fun y hy => by
        refine HigherCat.subsingleton_π₀_loops_congr
          (mappingFibration.π₀_mk_rigidified_fibre_eq π τ (pointSection p) s Z.property hS ?_ ?_)
          (hU p)
        · rw [← SSet.yonedaEquiv_comp,
            mappingFibration.sectionFibrePoint_constantsRigidSection_fst π τ (pointSection p) s]
        · have hy' : y = sectionFibrePoint (c ≫ r) s := pullback.hom_ext
            (hy.trans ((pullback.lift_fst _ _ _).trans (SSet.const_comp _ _)).symm)
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          rw [← SSet.yonedaEquiv_comp, hy', mappingFibration.sectionFibrePoint_comp,
            Category.assoc, hr, hi, mappingFibration.sectionFibrePoint_constantsSection]
    rw [← hr]
    have hcomp : overFibreMap (r ≫ pathFibreProduct.fst _ _) _ = _ :=
      pathFibreProduct.fibreMap_comp r (pathFibreProduct.fst
        (mappingFibration.evalSection (pointSection p) Z.obj) π)
          (resolvedPoint (squareZeroShift k T N n))
    rintro _ ⟨v, rfl⟩ _ ⟨v', rfl⟩
    rw [hcomp, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]
    exact congrArg _ (hrange ⟨v, rfl⟩ ⟨v', rfl⟩)
  let a := mappingFibration.precomp
    (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj
  let b := mappingFibration.precomp
    (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj
  let e := mappingFibration.evalSection (pointSection q) Z.obj
  have ha : a ≫ e = mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj := by
    rw [← hq]
    exact precomp_comp_evalSection _ q
  have hb : b ≫ e = mappingFibration.evalSection
      (pointSection (q ≫ pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj :=
    precomp_comp_evalSection _ q
  have hr := pathFibreProduct.exists_rigidifiedEnds a b e π Z.property
  rw [ha, hb] at hr
  obtain ⟨q₁, q₂, h₁, h₂⟩ := hr
  exact ⟨key _ _ q₁ h₁ hc₁, key _ _ q₂ h₂ hc₂⟩

/-- **Connected rigidified glued families over `T ⊕ N[n]`**, from the loops at the rigidified
constant families on the overlap over `T ⊕ N[n]` and on the line over `T ⊕ N[n + 1]`. -/
theorem subsingleton_π₀_glued_squareZeroShift (n : ℕ)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (hs : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k,
      SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N n).squareCone)
        (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)))
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) B)))
    (hU : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k,
      Subsingleton (SSet.π₀ (HigherCat.hoPullback
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
          (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
          (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))))))
    (h₀₁ : ∀ q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
        pullback (chartIncl k 0) (chartIncl k 1),
      Subsingleton (SSet.π₀ (HigherCat.hoPullback
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection q))
          (resolvedPoint (squareZeroShift k T N (n : ℕ))))
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection q))
          (resolvedPoint (squareZeroShift k T N (n : ℕ))))))) :
    Subsingleton (SSet.π₀ (algebraFibre (pathFibreProduct
        (pathFibreProduct.fst
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
          mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj))
      (squareZeroShift k T N n))) :=
  subsingleton_π₀_algebraFibre_rigidified η hk τ _
    (π₀_mk_ends_eq η τ _ (subsingleton_range_mapπ₀_ends η τ T N n hk hs hd hU)) h₀₁

end LanglandsStatement.ProjectiveLine

end
