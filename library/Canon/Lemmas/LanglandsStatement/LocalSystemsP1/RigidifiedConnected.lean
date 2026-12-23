import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.DerivedGeometry.Postnikov.SquareLoops
import Canon.Lemmas.InfinityCat.PathFibreProduct.ConnectedFibres
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedEquivalence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.ConstantClasses

/-!
# Connected fibres of the rigidified glued families on the projective line

The point with coordinate `1` lies on both charts of the projective line.  Where the two families
on the affine lines of every rigidified glued family lie in the component of the constant family
and the rigidified families on the overlap have connected loops at the constant one, the
rigidified glued families form a connected space.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_comp_pullback_fst_eq_chartLineOne`
* `LanglandsStatement.ProjectiveLine.subsingleton_π₀_algebraFibre_rigidified`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat InfinityCat.LeftLocalization Opposite HigherCat
open InfinityCat.mappingFibration (sectionFibrePoint constantFamilyPoint constantsRigidSection)
open SSet (leftFibrations pullbackFibreMap overFibreMap)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

/-- The point with coordinate `1` is a rational point of the overlap of the two charts. -/
theorem exists_comp_pullback_fst_eq_chartLineOne (k : Type u) [CommRing k] :
    ∃ q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ pullback (chartIncl k 0) (chartIncl k 1),
      q ≫ pullback.fst (chartIncl k 0) (chartIncl k 1) = chartLineOne k := by
  let g : Spec (CommRingCat.of k) ⟶ (projectiveLine k).left :=
    (chartLineOne k ≫ chartIncl k 0).left
  have hr : Set.range g ⊆ Set.range (chartIncl k 1).left := by
    rintro x ⟨v, rfl⟩
    refine (chart_zero_mem_opensRange_one_iff k ((chartLineOne k).left v)).2 ?_
    intro h
    have h₁ : MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : Fin 1 ↦ (1 : k))
        (MvPolynomial.X 0) ∈ v.asIdeal := h
    rw [MvPolynomial.eval₂Hom_X'] at h₁
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h₁)
  let p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k :=
    Over.homMk (IsOpenImmersion.lift (chartIncl k 1).left g hr) (by
      rw [← Over.w (chartIncl k 1), IsOpenImmersion.lift_fac_assoc]
      exact Over.w (chartLineOne k ≫ chartIncl k 0))
  exact ⟨pullback.lift (chartLineOne k) p
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac (chartIncl k 1).left g hr).symm),
    pullback.lift_fst _ _ _⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k}

omit [Algebra ℚ k] in
/-- Evaluation at the image of a point is evaluation at the point after restriction. -/
theorem precomp_comp_evalSection {X U : Over (Spec (CommRingCat.of k))} (c : U ⟶ X)
    (q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U) :
    mappingFibration.precomp (chartDeRhamMap c) Z.obj ≫
        mappingFibration.evalSection (pointSection q) Z.obj =
      mappingFibration.evalSection (pointSection (q ≫ c)) Z.obj := by
  rw [← pointSection_comp]
  refine Over.OverMorphism.ext ?_
  have h := mappingFibration.comp_evalSection_precomp (W := Z.obj) (chartDeRhamMap c)
    (pointSection q) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h
  exact h.symm

omit [Algebra ℚ k] in
/-- A map with the projection as adjunct splits evaluation at a rational point. -/
theorem exists_comp_evalSection_eq_id {U : Over (Spec (CommRingCat.of k))} :
    ∃ σ : Z.obj ⟶ mappingFibration (schemeDeRham U).obj Z.obj,
      (mappingFibration.uncurry σ).left = pullback.fst Z.obj.hom (schemeDeRham U).obj.hom ∧
      ∀ q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U,
        σ ≫ mappingFibration.evalSection (pointSection q) Z.obj = 𝟙 Z.obj := by
  obtain ⟨σ, hσ⟩ := mappingFibration.exists_uncurry_eq_fst (schemeDeRham U).obj Z.obj Z.property
  refine ⟨σ, hσ, fun q => Over.OverMorphism.ext
    ((mappingFibration.comp_evalSection_left _ σ).trans ?_)⟩
  rw [hσ]
  exact pullback.lift_fst _ _ _

/-- **Connected rigidified glued families.** -/
theorem subsingleton_π₀_algebraFibre_rigidified (η : classifyingPoints k H ⟶ Z.obj)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))
    (A : CommDGAlgCat.{u} k)
    (hends : ∀ y : (algebraFibre (pathFibreProduct
        (pathFibreProduct.fst
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
          mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) A) _⦋0⦌,
      SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _ ≫ pathFibreProduct.fst _ _)
          (resolvedPoint A)).app _ y) =
        SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := (schemeDeRham (chartLine k)).obj)
          (τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) (resolvedPoint A))) ∧
      SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _ ≫ pathFibreProduct.snd _ _)
          (resolvedPoint A)).app _ y) =
        SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := (schemeDeRham (chartLine k)).obj)
          (τ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) (resolvedPoint A))))
    (hloops : ∀ q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
        pullback (chartIncl k 0) (chartIncl k 1),
      Subsingleton (SSet.π₀ (hoPullback
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection q))
          (resolvedPoint A))
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection q))
          (resolvedPoint A))))) :
    Subsingleton (SSet.π₀ (algebraFibre (pathFibreProduct
      (pathFibreProduct.fst
        (mappingFibration.precomp
          (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
        (mappingFibration.precomp
          (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
        mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
      (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) A)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨q, hq⟩ := exists_comp_pullback_fst_eq_chartLineOne k
  obtain ⟨σ, hσ, hev⟩ := exists_comp_evalSection_eq_id (Z := Z) (U := chartLine k)
  have hS : leftFibrations (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom := by
    have := Z.property.innerFibration
    have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _)
      Z.property
  have hM : ∀ N : Over (animatedAlgebras k : SSet.{u + 1}),
      leftFibrations (mappingFibration N Z.obj).hom := fun N =>
    mappingFibration.leftFibrations_hom Z.property
  let a := mappingFibration.precomp
    (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj
  let b := mappingFibration.precomp
    (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj
  let e := mappingFibration.evalSection (pointSection q) Z.obj
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj :=
    Over.homMk (sliceEnd (torsorVertex H η)) rfl
  have ha : a ≫ e = mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj := by
    rw [← hq]
    exact precomp_comp_evalSection _ q
  have hb : b ≫ e = mappingFibration.evalSection
      (pointSection (q ≫ pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj :=
    precomp_comp_evalSection _ q
  let s := resolvedPoint A
  have : Subsingleton (SSet.π₀ (pullback (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom
      (SSet.const (X := Δ[0]) s))) :=
    SSet.subsingleton_π₀_fibre_of_rlp (rlp_slice_torsorVertex H η Z.property hk) s
  have := kanComplex_fibre_of_leftFibration Z.property s
  have := kanComplex_fibre_of_leftFibration hS s
  have := kanComplex_fibre_of_leftFibration
    (hM (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj) s
  have := kanComplex_hoPullback (overFibreMap e s) (overFibreMap π s)
  have := kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom e π (hM _) hS Z.property) s
  have := kanComplex_stdSimplex_zero.{u + 1}
  let t := SSet.yonedaEquiv (sectionFibrePoint τ s)
  -- the constant family is the value of the map with the projection as adjunct
  have ht : SSet.π₀.mk ((overFibreMap (π ≫ σ) s).app _ t) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint
        (N := (schemeDeRham (chartLine k)).obj) (τ ≫ π) s)) := by
    rw [← mappingFibration.π₀_mk_constantFamilyPoint_eq Z.property hσ, ← SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_comp, mappingFibration.sectionFibrePoint_comp,
      mappingFibration.sectionFibrePoint_comp]
    exact congrArg (fun g => SSet.π₀.mk (SSet.yonedaEquiv (sectionFibrePoint g s)))
      (Category.assoc τ π σ).symm
  revert hends
  rw [← ha]
  intro hends
  refine pathFibreProduct.subsingleton_π₀_fibre_rigidified (hM _) (hM _) (hM _) Z.property hS
    a b e π s σ (by rw [ha, hev]) σ (by rw [hb, hev]) t
    (fun y => ⟨(hends y).1.trans ht.symm, (hends y).2.trans ht.symm⟩) fun z hz => ?_
  let w := sectionFibrePoint (constantsRigidSection π τ (pointSection q)) s ≫
    pathFibreProduct.toFibreHoPullback e π s
  have hw : Subsingleton (SSet.π₀ (hoPullback w w)) :=
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _)
      (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreHoPullback e π s))
      (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.2.subsingleton
  refine subsingleton_π₀_loops_congr
    (mappingFibration.π₀_mk_rigidified_eq π τ (pointSection q) s Z.property hS ?_ ?_) hw
  · rw [← SSet.yonedaEquiv_comp]
    have hf : pathFibreProduct.toFibreHoPullback e π s ≫ hoPullback.fst _ _ =
        overFibreMap (pathFibreProduct.fst e π) s := hoPullback.mk_fst _ _ _ _ _
    rw [show w ≫ hoPullback.fst _ _ = constantFamilyPoint (τ ≫ π) s from
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf).trans
        (mappingFibration.sectionFibrePoint_constantsRigidSection_fst π τ _ s))]
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hoPullback.map_fst, ← Category.assoc,
      SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk]
    refine (congrArg (SSet.mapπ₀ (overFibreMap a s)) (hz.trans ht)).trans ?_
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, mappingFibration.constantFamilyPoint_precomp]

end LanglandsStatement.ProjectiveLine

end
