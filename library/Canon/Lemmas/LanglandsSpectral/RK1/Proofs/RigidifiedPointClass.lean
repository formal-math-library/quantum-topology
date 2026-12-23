import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeWeight
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.RigidifiedSectionWeights

/-!
# The classes of rigidified local systems at the base point

A family of local systems with values in `pt/𝔾ₘ` that is rigidified at a rational point `p` is
evaluated at `p` to the trivial torsor up to the homotopy of the rigidification.  So the universal
bundle is trivial there, and so is a Poincaré bundle at every multiple of `p`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.pointSection_eq_baseSection_comp`: the section at a point.
* `LanglandsSpectral.RK1.pullbackClass_universalBundle_rigidified`: the bundle at the base point.
* `LanglandsSpectral.RK1.pullbackClass_poincare_multiple_eq_one`: the multiples of a point;
  `LanglandsSpectral.RK1.pointBundleClass_comp_abelJacobi`: the class of the point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat
open DerivedGeometry.Prestack (sheafClass pullbackClass SheafClasses)
open ClassicalLanglands LanglandsStatement LanglandsStatement.RankOne

noncomputable section

namespace LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The map of points of a rational point. -/
abbrev pointMapOf (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map p)

/-- **The section of a rational point** is the base point followed by the map of the point. -/
theorem pointSection_eq_baseSection_comp (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    (ObjectProperty.homMk (pointSection p) : Prestack.point k ⟶ schemeDeRham X) =
      BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (pointMapOf p) := by
  have key : BasePoint.pointFunctor k ⋙
      CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map p) = pointElements p :=
    elements_functor_ext (fun _ => rfl) rfl
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext ?_ rfl))))
  exact congrArg (fun G : CommAlgCat.{u} k ⥤
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ↦
      (animatedAlgebras.reducedPiZero k).app n s ⋙ G) key.symm

variable [CharZero k] {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- **The bundle of a rigidified family at its base point is trivial.** -/
theorem pullbackClass_universalBundle_rigidified (hL : Prestack.IsLineBundle Z L)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj) {S : Prestack k}
    (h : S.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e) :
    pullbackClass (Prestack.prod.lift
        (ObjectProperty.homMk (h ≫ pathFibreProduct.fst _ e) : S ⟶ localSystems X Z)
        (Prestack.toPoint S ≫
          (ObjectProperty.homMk (pointSection p) : Prestack.point k ⟶ schemeDeRham X)))
      (sheafClass (universalBundle L)) = 1 := by
  let ev := mappingFibration.evalSection (pointSection p) Z.obj
  let e₀ : Prestack.point k ⟶ Z := ObjectProperty.homMk e
  have heval := points_lift_toPoint_universalLocalSystem
    (ObjectProperty.homMk (h ≫ pathFibreProduct.fst _ e) : S ⟶ localSystems X Z)
    (ObjectProperty.homMk (pointSection p) : Prestack.point k ⟶ schemeDeRham X)
  have h₀ : ι₀ ≫ h.left ▷ Δ[1] ≫ pathFibreProduct.homotopy ev e =
      ((h ≫ pathFibreProduct.fst ev e) ≫ ev).left := by
    rw [ι₀_comp_assoc, pathFibreProduct.ι₀_homotopy]
    exact (Category.assoc _ _ _).symm
  have h₁ : ι₁ ≫ h.left ▷ Δ[1] ≫ pathFibreProduct.homotopy ev e =
      Prestack.Hom.points (Prestack.toPoint S ≫ e₀) := by
    rw [ι₁_comp_assoc, pathFibreProduct.ι₁_homotopy, InfinityCat.pathFibreProduct.snd_eq_hom,
      ← Category.assoc, Over.w h]
    rfl
  have hK : (h.left ▷ Δ[1] ≫ pathFibreProduct.homotopy ev e) ≫ Z.proj =
      fst _ _ ≫ S.proj := by
    rw [Category.assoc]
    erw [pathFibreProduct.homotopy_hom]
    rw [whiskerRight_fst_assoc, Over.w h]
  obtain ⟨i⟩ := Prestack.nonempty_iso_underlyingPullback_of_homotopy _ hK
    (h₀.trans heval.symm) h₁ L
  rw [universalBundle, ← Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_pullbackClass]
  refine ((Prestack.pullbackClass_sheafClass _ _).trans
    (Prestack.sheafClass_eq_iff.2 ⟨i⟩)).trans ?_
  rw [← Prestack.pullbackClass_sheafClass, ← Prestack.pullbackClass_pullbackClass,
    pullbackClass_point_eq_one hL, map_one]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **A Poincaré bundle is trivial at the multiples of a point** where the universal bundle of a
family is. -/
theorem pullbackClass_poincare_multiple_eq_one (hP : HasPoincareLaws L a m P)
    (hm : HasTensorValues m) (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {S : Prestack k}
    (h : S ⟶ localSystems X Z)
    (hp : pullbackClass (Prestack.prod.lift h (Prestack.toPoint S ≫
        (ObjectProperty.homMk (pointSection p) : Prestack.point k ⟶ schemeDeRham X)))
      (sheafClass (universalBundle L)) = 1)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) (n : ℤ)
    (hF : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) =
      pointBundleClass (((pointMapOf p).comp a).obj (groundObject k))
        (((pointMapOf p).comp a).w_obj _) ^ n) :
    pullbackClass (Prestack.prod.lift h (LanglandsStatement.constantMap S F)) (sheafClass P) =
      1 := by
  let v (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory) :=
    pullbackClass (Prestack.prod.lift h (LanglandsStatement.constantMap S F)) (sheafClass P)
  have hfc : ∀ y, familyClass (Prestack.isSymmetricMonoidal_qcoh S) h P y =
      pullbackClass (Prestack.prod.lift h y) (sheafClass P) :=
    fun y => (Prestack.pullbackClass_sheafClass _ _).symm
  have hcongr : ∀ F G, pointBundleClass (F.obj (groundObject k)) (F.w_obj _) =
      pointBundleClass (G.obj (groundObject k)) (G.w_obj _) → v F = v G := fun F G e =>
    (hfc _).symm.trans ((familyClass_constantMap_congr _ h F G e).trans (hfc _))
  have hmul : ∀ F G, v ((ClassicalPrestack.prodLift F G).comp m) = v F * v G := fun F G => by
    refine (hfc _).symm.trans ((congrArg (familyClass _ h P)
      (constantMap_comp S _ m)).trans ((hP.toSkeleton_familyValue_mul _ h _).trans ?_))
    exact congrArg₂ (· * ·)
      ((congrArg (familyClass _ h P) (constantMap_prodLift_fst S F G)).trans (hfc _))
      ((congrArg (familyClass _ h P) (constantMap_prodLift_snd S F G)).trans (hfc _))
  have hu : ∀ F, IsUnit (v F) := fun F => (isUnit_sheafClass hP.1).map _
  have hpv : v ((pointMapOf p).comp a) = 1 := by
    refine Eq.trans ?_ hp
    have hU : pullbackClass (Prestack.prod.map (𝟙 (localSystems X Z))
        (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)) (sheafClass P) =
        sheafClass (universalBundle L) :=
      (Prestack.pullbackClass_sheafClass _ _).trans (Prestack.sheafClass_eq_iff.2 hP.2.1)
    refine Eq.trans ?_ ((congrArg (pullbackClass _) hU.symm).trans
      (Prestack.pullbackClass_pullbackClass _ _ _)).symm
    refine congrArg (fun g => pullbackClass g (sheafClass P)) ?_
    refine Eq.trans ?_ (Prestack.prod.lift_map _ _ _ _).symm
    rw [Category.comp_id]
    refine congrArg (Prestack.prod.lift h) ?_
    rw [constantMap_comp, pointSection_eq_baseSection_comp]
    exact congrArg (· ≫ ClassicalPrestack.deRhamMap a) (Category.assoc _ _ _)
  choose G hG using exists_pointBundleClass_eq (X := X) (k := k)
  let φ := MonoidHom.mk' (fun b => (hu (G b)).unit) fun b b' =>
    Units.ext ((hcongr _ _ ((hG _).trans ((pointBundleClass_prodLift hm (G b) (G b')).trans
      (congrArg₂ (· * ·) (hG b) (hG b'))).symm)).trans (hmul (G b) (G b')))
  let c := pointBundleClass (((pointMapOf p).comp a).obj (groundObject k))
    (((pointMapOf p).comp a).w_obj _)
  have hc : φ c = 1 := Units.ext ((hcongr _ _ (hG c)).trans hpv)
  refine (hcongr F (G (c ^ n)) (hF.trans (hG _).symm)).trans ?_
  change ((φ (c ^ n) : (SheafClasses S)ˣ) : SheafClasses S) = 1
  rw [map_zpow, hc, one_zpow, Units.val_one]

omit [CharZero k] in
/-- An Abel–Jacobi map sends a rational point to the inverse of the class of its ideal. -/
theorem pointBundleClass_comp_abelJacobi (ha : HasPointValues a)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    pointBundleClass (((pointMapOf p).comp a).obj (groundObject k))
        (((pointMapOf p).comp a).w_obj _) =
      (Autoduality.graphIdealClass ((groundObject k).2 ≫ p))⁻¹ := by
  let G := pointMapOf p
  let φ := (algSpec (CommRingCat.of k)).map (eqToHom ((G.comp a).w_obj (groundObject k))).op
  let z : (algSpec (CommRingCat.of k)).obj
      (op ((picardPrestack X).p.obj (a.obj (G.obj (groundObject k))))) ⟶ X :=
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
      (eqToHom (a.w_obj (G.obj (groundObject k))).symm) (G.obj (groundObject k)).2
  have hz : φ ≫ z = (groundObject k).2 ≫ p := map_eqToHom_comp_map_eqToHom rfl _ _
  obtain ⟨i⟩ := ha (G.obj (groundObject k))
  have h₁ : Scheme.LineClass.mk (bundleAt (a.obj (G.obj (groundObject k))))
      ((a.obj (G.obj (groundObject k)) :
        Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property) *
      Autoduality.graphIdealClass z = 1 := Scheme.LineClass.mk_eq_mk_iff.2 ⟨i⟩
  refine eq_inv_of_mul_eq_one_left (Eq.trans ?_
    ((map_mul (Scheme.LineClass.pullback _) _ _).symm.trans
    ((congrArg (Scheme.LineClass.along (X ◁ φ)) h₁).trans (map_one _))))
  exact congrArg (_ * ·) ((congrArg Autoduality.graphIdealClass hz).symm.trans
    (Autoduality.along_graphIdealClass φ z).symm)

end LanglandsSpectral.RK1

end
