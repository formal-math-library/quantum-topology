import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.LanglandsStatement.Whittaker.ClassComparison
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SectionTransformation
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekCrystalsEquivalence

/-!
# Sheaves on the line along a function

A function `t` on an affine scheme gives a map to the line. A sheaf on the de Rham prestack of the
line, pulled back along it, has at a point of finite type with algebra `A` the value of the sheaf at
the resolution of `A` with the class of `t` in its reduced components.

## Main definitions and results

* `DerivedGeometry.functionClass t z`: the class of a function at a point;
* `DerivedGeometry.exists_restrictSchemeDeRham_pullback_eq`: the values of the pulled back sheaf.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open AlgebraicGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap pointFunctor pointSpec sliceSection
  sliceSection_comp sliceToScheme)
open DerivedGeometry.SmoothCrystals

namespace DerivedGeometry

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- A chain of functors on nerves, of which one passes through a simplicial set. -/
theorem nerveMap_chain {C₁ C₂ C₃ C₄ C₅ : Type (u + 1)} [Category.{u} C₁] [Category.{u} C₂]
    [Category.{u} C₃] [Category.{u} C₄] [Category.{u} C₅] (F₁ : C₁ ⥤ C₂) (F₂ : C₂ ⥤ C₃)
    (F₃ : C₃ ⥤ C₄) (F₄ : C₄ ⥤ C₅) {Z : SSet.{u + 1}} {p : nerve C₂ ⟶ Z} {q : Z ⟶ nerve C₃}
    (h : p ≫ q = nerveMap F₂) :
    (nerveMap F₁ ≫ p) ≫ (q ≫ nerveMap F₃) ≫ nerveMap F₄ = nerveMap (F₁ ⋙ F₂ ⋙ F₃ ⋙ F₄) := by
  rw [Category.assoc, Category.assoc, ← Category.assoc p, h]
  rfl

/-- A map from a point of the line is known from its map of algebras. -/
theorem eq_point_of_sliceToScheme {t : R}
    (y : ((affineLine k).mapsFrom (affineLine.point k (.of k R) t)).Elements) {A : CommAlgCat.{u} k}
    (f : CommAlgCat.of k R ⟶ A)
    (h : (sliceToScheme (affineLine k) (𝟙 (pointSpec (affineLine.point k (.of k R) t)))).obj y =
      Functor.elementsMk _ A ((algSpec (CommRingCat.of k)).map f.op)) :
    y.1 = affineLine.point k A (f.hom t) := by
  obtain ⟨⟨A', x'⟩, ⟨m⟩⟩ := y
  obtain rfl : A' = A := congrArg Sigma.fst h
  have h₁ : (algSpec (CommRingCat.of k)).map m.val.op ≫ 𝟙 _ =
      (algSpec (CommRingCat.of k)).map f.op :=
    eq_of_heq (Sigma.mk.inj h).2
  obtain rfl : m.val = f := Quiver.Hom.op_inj ((algSpec.fullyFaithful
    (R := CommRingCat.of k)).map_injective ((Category.comp_id _).symm.trans h₁))
  exact congrArg (affineLine.point k A') m.2.symm

variable [CharZero k]

/-- The point of the scheme of a point in the reduction. -/
theorem ReductionPoint.toSchemePoint_obj {X : Over (Spec (CommRingCat.of k))}
    (w : ReductionPoint X) : (ReductionPoint.toSchemePoint X).obj w =
      Functor.elementsMk _ ((resolvedReduction k).obj w.1.obj)
        (((Scheme.schemePoints (CommRingCat.of k)).obj X).map
          ((resolvedReductionIso k).inv.app w.1.obj) w.2) :=
  rfl

/-- The point of the scheme of a point of finite type. -/
theorem ClassicalPoint.toSchemePoint_toReductionPoint {X : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X)
    (z : (finiteTypePoints k R).FullSubcategory) :
    (ReductionPoint.toSchemePoint X).obj ((ClassicalPoint.toReductionPoint p).obj z) =
      Functor.elementsMk _ ((resolvedReduction k).obj z.obj.alg)
        ((algSpec (CommRingCat.of k)).map (ClassicalPoint.reduced z.obj ≫
          (resolvedReductionIso k).inv.app z.obj.alg).op ≫ p) := by
  refine (ReductionPoint.toSchemePoint_obj _).trans ?_
  refine congrArg (Functor.elementsMk _ ((resolvedReduction k).obj z.obj.alg)) ?_
  change (algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app z.obj.alg).op ≫
    (algSpec (CommRingCat.of k)).map (ClassicalPoint.reduced z.obj).op ≫ p = _
  rw [op_comp, Functor.map_comp, Category.assoc]

variable (k R) in
/-- The models of the points of finite type. -/
abbrev finiteTypeModels : (finiteTypePoints k R).FullSubcategory ⥤ (semifreeAlgebras k).Obj :=
  (finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙ algebraConstantForms k

variable (t : R)

/-- The points of finite type of an algebra, as dg points of the line along a function. -/
def functionPoints : nerve (finiteTypePoints k R).FullSubcategory ⟶
    (Prestack.dgPoints (affineLine k).deRham : SSet.{u + 1}) :=
  (nerveMap (ClassicalPoint.toReductionPoint (R := R)
      (𝟙 (pointSpec (affineLine.point k (.of k R) t)))) ≫ ReductionPoint.toSchemeDeRhamPoints _) ≫
    Prestack.dgPointsMap (deRhamMap (pointFunctor (affineLine k) (𝟙 (pointSpec _))))

/-- Their algebras are the models. -/
theorem functionPoints_algebra :
    functionPoints (k := k) t ≫ Prestack.dgPoints.algebra _ =
      nerveMap (finiteTypeModels k R) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra _)).trans
    (ClassicalPoint.toSchemeDeRhamPoints_algebra (R := R)
      (𝟙 (pointSpec (affineLine.point k (.of k R) t)))))

/-- Their points of the line. -/
theorem functionPoints_classicalPoints :
    functionPoints (k := k) t ≫ ClassicalPrestack.classicalPoints (affineLine k) =
      nerveMap (ClassicalPoint.toReductionPoint (R := R)
          (𝟙 (pointSpec (affineLine.point k (.of k R) t))) ⋙
        ReductionPoint.toSchemePoint _ ⋙ sliceSection (affineLine k) (𝟙 _) ⋙
          CategoryOfElements.π ((affineLine k).mapsFrom _)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (ClassicalPrestack.dgPointsMap_pointFunctor_classicalPoints (affineLine k)
      (𝟙 (pointSpec (affineLine.point k (.of k R) t))))).trans ?_)
  exact nerveMap_chain _ _ _ _
    (ReductionPoint.toSchemeDeRhamPoints_point (pointSpec (affineLine.point k (.of k R) t)))

/-- **The class of a function** at a point of finite type, on its resolution. -/
def functionClass (z : (finiteTypePoints k R).FullSubcategory) :
    (semifreeClasses k).obj ((finiteTypeModels k R).obj z) :=
  show (resolvedReduction k).obj z.obj.alg from
    (ClassicalPoint.reduced z.obj ≫ (resolvedReductionIso k).inv.app z.obj.alg).hom t

/-- The point of the line is the class of the function. -/
theorem sliceSection_toReductionPoint_obj (z : (finiteTypePoints k R).FullSubcategory) :
    (CategoryOfElements.π ((affineLine k).mapsFrom (affineLine.point k (.of k R) t))).obj
      ((sliceSection (affineLine k) (𝟙 _)).obj ((ReductionPoint.toSchemePoint _).obj
        ((ClassicalPoint.toReductionPoint (R := R)
          (𝟙 (pointSpec (affineLine.point k (.of k R) t)))).obj z))) =
      affineLine.point k ((resolvedReduction k).obj z.obj.alg) (functionClass t z) := by
  refine eq_point_of_sliceToScheme _ (ClassicalPoint.reduced z.obj ≫
    (resolvedReductionIso k).inv.app z.obj.alg) ?_
  refine (Functor.congr_obj (sliceSection_comp (affineLine k)
    (𝟙 (pointSpec (affineLine.point k (.of k R) t)))) _).trans ?_
  exact (ClassicalPoint.toSchemePoint_toReductionPoint (R := R)
    (𝟙 (pointSpec (affineLine.point k (.of k R) t))) z).trans
      (congrArg (Functor.elementsMk _ _) (Category.comp_id _))

/-- The dg points of a function are the models with its classes. -/
theorem exists_nerveMap_comp_linePoints_eq :
    ∃ hx : ∀ {z w : (finiteTypePoints k R).FullSubcategory} (f : z ⟶ w),
        (semifreeClasses k).map ((finiteTypeModels k R).map f) (functionClass t z) =
          functionClass t w,
      nerveMap (elementsFunctor (G := semifreeClasses k) (B := finiteTypeModels k R)
        (functionClass t) hx) ≫ linePoints k = functionPoints t := by
  obtain ⟨c, hc, hb⟩ := exists_hom_linePoints (functionPoints t) (nerveMap (finiteTypeModels k R))
    (functionPoints_algebra t)
  let F : (finiteTypePoints k R).FullSubcategory ⥤ (semifreeClasses k).Elements :=
    functorOfNerveMap.{u, u + 1} c
  have hn : nerveMap F = c := nerveMap_functorOfNerveMap.{u, u + 1} c
  have hF' : F ⋙ CategoryOfElements.π (semifreeClasses k) = finiteTypeModels k R := by
    refine NerveCone.nerveMap_injective.{u, u + 1} (Eq.trans ?_ hb)
    rw [← hn]
    rfl
  obtain ⟨x, hx, hF⟩ := exists_eq_elementsFunctor F hF'
  have hc' : nerveMap (elementsFunctor x hx) = c := hF ▸ hn
  have key (z) : x z = functionClass t z := by
    have h : elementsFunctor x hx ⋙
        Functor.Elements.precomp (reducedSemifreePiZero k) (forget (CommAlgCat.{u} k)) =
      ClassicalPoint.toReductionPoint (R := R) (𝟙 (pointSpec (affineLine.point k (.of k R) t))) ⋙
        ReductionPoint.toSchemePoint _ ⋙ sliceSection (affineLine k) (𝟙 _) ⋙
          CategoryOfElements.π ((affineLine k).mapsFrom _) := by
      refine NerveCone.nerveMap_injective (Eq.trans ?_ (functionPoints_classicalPoints t))
      refine Eq.trans ?_ (congrArg (· ≫ ClassicalPrestack.classicalPoints (affineLine k)) hc)
      exact (nerveMap_comp _ _).trans
        ((congrArg₂ (· ≫ ·) hc' (linePoints_classes k).symm).trans (Category.assoc _ _ _).symm)
    exact eq_of_heq (Sigma.mk.inj ((Functor.congr_obj h z).trans
      (sliceSection_toReductionPoint_obj t z))).2
  obtain rfl : x = functionClass t := funext key
  exact ⟨hx, (congrArg (· ≫ linePoints k) hc').trans hc⟩

/-- **A sheaf on the line pulled back along a function** has its values at the classes of the
function. -/
theorem exists_restrictSchemeDeRham_pullback_eq
    (e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ hx : ∀ {z w : (finiteTypePoints k R).FullSubcategory} (f : z ⟶ w),
        (semifreeClasses k).map ((finiteTypeModels k R).map f) (functionClass t z) =
          functionClass t w,
      (homVertexEquiv _ _).symm ((restrictSchemeDeRham (R := R)
          (𝟙 (pointSpec (affineLine.point k (.of k R) t)))).app _
        ((Prestack.underlyingPullback (deRhamMap (pointFunctor (affineLine k)
          (𝟙 (pointSpec _))))).app _ e)).1.1.1 =
      nerveMap (elementsFunctor (G := semifreeClasses k) (B := finiteTypeModels k R)
        (functionClass t) hx) ≫ classesFamily e := by
  obtain ⟨hx, h⟩ := exists_nerveMap_comp_linePoints_eq (k := k) t
  refine ⟨hx, (homVertexEquiv_underlyingMap_restrictTo _ _ _).trans ?_⟩
  refine Eq.trans ?_ ((congrArg (· ≫ Prestack.sectionMap _ e) h.symm).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  unfold Prestack.sectionMap
  rfl

end DerivedGeometry

end
