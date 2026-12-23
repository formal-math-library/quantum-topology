import Canon.Lemmas.Manifold.TorusIntersectionForm
import Canon.Lemmas.SingularCohomology.LoopClassKronecker
import Canon.Lemmas.Surface.TorusHomologyAction
import Canon.Models.FirstHomology

/-!
# The intersection form of the torus

`FirstHomology.torusForm R` is the alternating form on the first homology of the product of two
circles, with coefficients in `R`, that has the value `1` on the two circles. The official
intersection form of an oriented manifold is `Manifold.IsHomologyIntersectionForm`, over the
integers. On the flat torus, which is the product of two circles, the two agree.

## Main results

* `Published2.Links.TorusForm.isHomologyIntersectionForm_iff`: a form on the first homology of the
  flat torus is its official intersection form exactly when it is `torusForm ℤ`.
* `Published2.Links.TorusForm.torusForm_cls`: over any ring, `torusForm R` has on the classes of
  loops the values of `torusForm ℤ`.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Manifold Simplicial
open FirstHomology (H1 cls torusForm muLoop lamLoop)

namespace Published2.Links.TorusForm

/-- A map of coefficients applies to the coefficient of each simplex. -/
theorem ι_chainComplexFunctor_map {C : Type*} [Category* C] [Preadditive C]
    [Limits.HasCoproducts.{0} C] {R S : C} (c : R ⟶ S) (X : SSet.{0}) {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (((SSet.chainComplexFunctor C).map c).app X).f n =
      c ≫ X.ιChainComplex x :=
  Limits.Sigma.ι_map (fun _ : X _⦋n⦌ => c) x

/-- The integers as the coefficients of the official homology. -/
def coeffIso : (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ) ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
  ULift.moduleEquiv.symm.toModuleIso

/-- The product of two circles as the flat torus. -/
def flat : Circle × Circle ≃ₜ FlatTorus 2 :=
  ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
    (AddCircle.homeomorphCircle one_ne_zero).symm).trans
      (Homeomorph.finTwoArrow (X := UnitAddCircle)).symm

/-- The first homology of the product of two circles as that of the flat torus, with the
coefficients of the official homology. -/
def toFlat : H1 ℤ (Circle × Circle) ≃ₗ[ℤ]
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso coeffIso).app _ ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj _).mapIso
      (TopCat.isoOfHomeo flat)).toLinearEquiv

/-- The class of a loop, with the coefficients of the official homology. -/
theorem coeff_cls {X : Type} [TopologicalSpace X] {a : X} (γ : Path a a) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map coeffIso.hom).app (TopCat.of X)).hom
        (cls ℤ γ) =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv a
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  have hι : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyι 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hι
  refine Eq.trans ?_ (Hurewicz.homologyι_loopClass_mk (R := ℤ)
    (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) γ).symm
  rw [FirstHomology.cls_eq_loopClass]
  let f := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map coeffIso.hom).app (TopCat.of X)
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.homologyι_naturality f 1)
    (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) a
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
  have h₂ := Hurewicz.homologyι_loopClass_mk (R := ℤ) (A₀ := ModuleCat.of ℤ ℤ)
    (LinearEquiv.refl ℤ ℤ) γ
  refine h₁.trans ((congrArg (HomologicalComplex.opcyclesMap f 1).hom h₂).trans
    ((ConcreteCategory.congr_hom (HomologicalComplex.p_opcyclesMap f 1) _).trans ?_))
  exact congrArg (ModuleCat.Hom.hom _) (ConcreteCategory.congr_hom (ι_chainComplexFunctor_map
    coeffIso.hom (TopCat.toSSet.obj (TopCat.of X)) (Hurewicz.pathSimplex γ)) (1 : ℤ))

theorem toFlat_apply (x : H1 ℤ (Circle × Circle)) :
    toFlat x = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (flat : C(_, _)))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map coeffIso.hom).app
          (TopCat.of (Circle × Circle))).hom x) :=
  rfl

/-- The class of a loop in the product of two circles goes to the class of its image. -/
theorem toFlat_cls {a : Circle × Circle} (γ : Path a a) :
    toFlat (cls ℤ γ) =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv (flat a)
        (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map flat.continuous)))) := by
  rw [toFlat_apply, coeff_cls, Hurewicz.loopClass_map]
  rfl

/-- The value of a cocycle of the flat torus on the class of a loop that runs along a segment. -/
theorem kronecker_toFlat_cls (φ : singularCocyclesB ℤ (FlatTorus 2) ℤ 1)
    {a : Circle × Circle} (γ : Path a a) (P Q : EuclideanSpace ℝ (Fin 2))
    (h : ∀ t : unitInterval, FlatTorus.projMap 2 ((1 - (t : ℝ)) • P + (t : ℝ) • Q) = flat (γ t)) :
    singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (Submodule.Quotient.mk φ)
      (toFlat (cls ℤ γ)) = φ.1 (SingularSimplex.seg (FlatTorus.projMap 2) P Q) := by
  rw [toFlat_cls, singularCohomologyB.kronecker_mk_loopClass,
    SingularSimplex.seg_eq_ofPath _ P Q (γ.map flat.continuous) h]

/-- A point of the plane in the flat torus and in the product of two circles. -/
theorem projMap_eq_flat {z w : Circle} {x y : ℝ} {P : EuclideanSpace ℝ (Fin 2)} :
    P 0 = x → P 1 = y → Circle.exp (2 * Real.pi * x) = z → Circle.exp (2 * Real.pi * y) = w →
      FlatTorus.projMap 2 P = flat (z, w) := by
  rintro rfl rfl rfl rfl
  rw [← Homeomorph.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · change AddCircle.homeomorphCircle one_ne_zero ((P 0 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  · change AddCircle.homeomorphCircle one_ne_zero ((P 1 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

/-- The first circle goes to the first circle of the flat torus. -/
theorem toFlat_muLoop : toFlat (cls ℤ muLoop) = FlatTorus.circleOne := by
  refine FlatTorus.windingValues_injective (Eq.trans ?_ FlatTorus.windingValues_circleOne.symm)
  have h (t : unitInterval) : FlatTorus.projMap 2
      ((1 - (t : ℝ)) • FlatTorus.pt 0 0 + (t : ℝ) • FlatTorus.pt 1 0) = flat (muLoop t) :=
    projMap_eq_flat (x := t) (y := 0) (by simp [FlatTorus.pt]) (by simp [FlatTorus.pt]) rfl
      (by simp)
  exact Prod.ext
    ((kronecker_toFlat_cls _ muLoop _ _ h).trans (FlatTorus.windingCocycleOne_lower ℤ))
    ((kronecker_toFlat_cls _ muLoop _ _ h).trans (FlatTorus.windingCocycleTwo_lower ℤ))

/-- The second circle goes to the second circle of the flat torus. -/
theorem toFlat_lamLoop : toFlat (cls ℤ lamLoop) = FlatTorus.circleTwo := by
  refine FlatTorus.windingValues_injective (Eq.trans ?_ FlatTorus.windingValues_circleTwo.symm)
  have h (t : unitInterval) : FlatTorus.projMap 2
      ((1 - (t : ℝ)) • FlatTorus.pt 0 0 + (t : ℝ) • FlatTorus.pt 0 1) = flat (lamLoop t) :=
    projMap_eq_flat (x := 0) (y := t) (by simp [FlatTorus.pt]) (by simp [FlatTorus.pt]) (by simp)
      rfl
  exact Prod.ext
    ((kronecker_toFlat_cls _ lamLoop _ _ h).trans (FlatTorus.windingCocycleOne_left ℤ))
    ((kronecker_toFlat_cls _ lamLoop _ _ h).trans (FlatTorus.windingCocycleTwo_left ℤ))

/-- The duality form of the flat torus is the form of the product of two circles. -/
theorem homologyForm_toFlat (x y : H1 ℤ (Circle × Circle)) :
    FlatTorus.homologyForm (toFlat x) (toFlat y) = torusForm ℤ x y := by
  have h (v : H1 ℤ (Circle × Circle)) : toFlat v = FirstHomology.deg1 ℤ v • FlatTorus.circleOne +
      FirstHomology.deg2 ℤ v • FlatTorus.circleTwo := by
    have h' := congrArg toFlat (FirstHomology.deg_decomp ℤ v).symm
    rw [map_add] at h'
    rw [h', ← toFlat_muLoop, ← toFlat_lamLoop, ← map_zsmul, ← map_zsmul]
    congr 2 <;> exact int_smul_eq_zsmul _ _ _
  rw [h x, h y]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    FlatTorus.homologyForm_self, FlatTorus.homologyForm_circleOne_circleTwo,
    FlatTorus.homologyForm_circleTwo_circleOne, FirstHomology.torusForm_apply]
  ring

/-- **The intersection form of the torus.** A bilinear form on the first homology of the flat torus
is its official intersection form exactly when it is `torusForm ℤ`, read in the product of two
circles. -/
theorem isHomologyIntersectionForm_iff
    (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)))) :
    IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1) Q ↔
      ∀ x y : H1 ℤ (Circle × Circle), Q (toFlat x) (toFlat y) = torusForm ℤ x y := by
  have h₀ := FlatTorus.isHomologyIntersectionForm_homologyForm
  have key : IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1) Q ↔
      Q = FlatTorus.homologyForm := by
    refine ⟨fun h => ?_, fun h => h ▸ h₀⟩
    obtain ⟨⟨μ, hμ, hsurj⟩, hQ⟩ := h
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    obtain ⟨α, hα⟩ := hsurj x
    obtain ⟨β, hβ⟩ := hsurj y
    rw [hQ μ α β x y hμ hα hβ, h₀.2 μ α β x y hμ hα hβ]
  refine key.trans ⟨fun h x y => h ▸ homologyForm_toFlat x y, fun h => ?_⟩
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := toFlat.surjective x
  obtain ⟨y, rfl⟩ := toFlat.surjective y
  rw [h, homologyForm_toFlat]

/-- Over any commutative ring the form has on the classes of two loops the value that it has over
the integers. -/
theorem torusForm_cls (R : Type) [CommRing R] {a b : Circle × Circle} (γ : Path a a)
    (δ : Path b b) :
    torusForm R (cls R γ) (cls R δ) = (torusForm ℤ (cls ℤ γ) (cls ℤ δ) : R) := by
  have h₁ (S : Type) [CommRing S] {a : Circle × Circle} (γ : Path a a) :
      FirstHomology.deg1 S (cls S γ) = FirstHomology.Winding.wn (γ.map continuous_fst) := by
    rw [FirstHomology.deg1_apply, FirstHomology.H1map_cls, FirstHomology.circleEquiv_apply]
    exact FirstHomology.circleDeg_cls S _
  have h₂ (S : Type) [CommRing S] {a : Circle × Circle} (γ : Path a a) :
      FirstHomology.deg2 S (cls S γ) = FirstHomology.Winding.wn (γ.map continuous_snd) := by
    rw [FirstHomology.deg2_apply, FirstHomology.H1map_cls, FirstHomology.circleEquiv_apply]
    exact FirstHomology.circleDeg_cls S _
  simp only [FirstHomology.torusForm_apply, h₁, h₂]
  push_cast
  ring

end Published2.Links.TorusForm
