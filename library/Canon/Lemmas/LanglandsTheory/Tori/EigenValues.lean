import Canon.Lemmas.LanglandsStatement.RankOne.PoincareHomotopy
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareWeights

/-!
# A Poincaré bundle along modifications of line bundles at points of the curve

Adding a point of the curve to a family of line bundles multiplies the value of a Poincaré bundle
by the universal local system at that point, so two families that differ by adding finitely many
points on one side and finitely many on the other have values that differ by the corresponding
product of universal local systems and their inverses: the Hecke eigen property of the bundle.

## Main definitions

* `LanglandsTheory.addPoint`, `LanglandsTheory.addPoints`: families of line bundles with points added.
* `LanglandsTheory.universalClass`: the class of the universal local system at a family of points.

## Main results

* `LanglandsTheory.familyClass_deRhamMap_eq`: isomorphic families have equal classes.
* `LanglandsTheory.familyClass_addPoint`, `LanglandsTheory.familyClass_addPoints`: adding points.
* `LanglandsTheory.familyClass_mul_prod_eq`: families that differ by points on both sides.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
open InfinityCat InfinityCat.Operators ClassicalLanglands LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  {Y : ClassicalPrestack k} {W : Prestack k}

/-- A family of line bundles with a point of the curve added: its product under `m` with the image
of the point under `a`. -/
abbrev addPoint (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (x : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) :
    Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  (ClassicalPrestack.prodLift F (x.comp a)).comp m

/-- A family of line bundles with a list of points of the curve added, one after another. -/
abbrev addPoints (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (l : List (Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)) :
    Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  l.foldl (addPoint a m) F

/-- The class of the universal local system at a family `h` of local systems and `x` of points. -/
abbrev universalClass (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
    (L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) (h : W ⟶ localSystems X Z)
    (x : W ⟶ schemeDeRham X) :=
  toSkeleton (underlyingColour (C := ⟨(Prestack.QCohTensor W : SSet.{u + 1}),
    Prestack.qcohProj W, hW⟩) ((Prestack.underlyingPullback (Prestack.prod.lift h x ≫
      (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z))).app (op ⦋0⦌) L))

/-- Isomorphic families of line bundles have the same class. -/
theorem familyClass_deRhamMap_eq (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
    (h : W ⟶ localSystems X Z) (T : W ⟶ Y.deRham)
    {F G : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory} (α : F ⟶ G) :
    familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap F) =
      familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap G) := by
  obtain ⟨i⟩ := nonempty_iso_familyValue_deRhamMap h P T α
  exact Quotient.sound ⟨(underlyingToColours
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩).mapIso i⟩

/-- The class at the image of a family of points is the universal class there. -/
theorem familyClass_abelJacobi (hP : HasPoincareLaws L a m P)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (x : W ⟶ schemeDeRham X) :
    familyClass hW h P (x ≫ ClassicalPrestack.deRhamMap a) = universalClass hW L h x := by
  obtain ⟨i⟩ := hP.nonempty_iso_familyValue_abelJacobi h x
  exact Quotient.sound ⟨(underlyingToColours
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩).mapIso i⟩

section Composites

variable {A B C : ClassicalPrestack k}

omit [Algebra ℚ k] in
/-- A composite of de Rham maps after a map into the source. -/
theorem deRhamMap_comp_assoc (T : W ⟶ A.deRham) (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    T ≫ ClassicalPrestack.deRhamMap (F.comp G) =
      (T ≫ ClassicalPrestack.deRhamMap F) ≫ ClassicalPrestack.deRhamMap G :=
  (congrArg (T ≫ ·) (show ClassicalPrestack.deRhamMap (F.comp G) =
    ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G from rfl)).trans
      (Category.assoc _ _ _).symm

omit [Algebra ℚ k] in
/-- The first component of a pair of morphisms. -/
theorem prodLift_comp_fst (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : A.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    (ClassicalPrestack.prodLift F G).comp
      (ClassicalPrestack.fiberProductFst B.toFinal C.toFinal) = F :=
  rfl

omit [Algebra ℚ k] in
/-- The second component of a pair of morphisms. -/
theorem prodLift_comp_snd (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : A.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    (ClassicalPrestack.prodLift F G).comp
      (ClassicalPrestack.fiberProductSnd B.toFinal C.toFinal) = G :=
  rfl

end Composites

/-- **Adding a point multiplies by the universal local system there.** -/
theorem familyClass_addPoint (hP : HasPoincareLaws L a m P)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (T : W ⟶ Y.deRham) (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (x : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) :
    familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap (addPoint a m F x)) =
      familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap F) *
        universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap x) := by
  have e₀ := deRhamMap_comp_assoc T (ClassicalPrestack.prodLift F (x.comp a)) m
  have e₁ : (T ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F (x.comp a))) ≫
      ClassicalPrestack.deRhamMap (picardSquareFst X) = T ≫ ClassicalPrestack.deRhamMap F :=
    (deRhamMap_comp_assoc T _ _).symm.trans (congrArg (T ≫ ClassicalPrestack.deRhamMap ·)
      (prodLift_comp_fst F (x.comp a)))
  have e₂ : (T ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F (x.comp a))) ≫
      ClassicalPrestack.deRhamMap (picardSquareSnd X) =
        (T ≫ ClassicalPrestack.deRhamMap x) ≫ ClassicalPrestack.deRhamMap a :=
    ((deRhamMap_comp_assoc T _ _).symm.trans (congrArg (T ≫ ClassicalPrestack.deRhamMap ·)
      (prodLift_comp_snd F (x.comp a)))).trans (deRhamMap_comp_assoc T x a)
  exact (congrArg (familyClass hW h P) e₀).trans ((hP.toSkeleton_familyValue_mul hW h _).trans
    (congrArg₂ (· * ·) (congrArg (familyClass hW h P) e₁)
      ((congrArg (familyClass hW h P) e₂).trans (familyClass_abelJacobi hP hW h _))))

/-- **Adding points multiplies by the product of the universal local systems there.** -/
theorem familyClass_addPoints (hP : HasPoincareLaws L a m P)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (T : W ⟶ Y.deRham) (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (l : List (Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)) :
    familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap (addPoints a m F l)) =
      familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap F) *
        (l.map fun x => universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap x)).prod := by
  induction l generalizing F with
  | nil => exact (mul_one _).symm
  | cons x l ih =>
    exact ((ih (addPoint a m F x)).trans (congrArg (· * _)
      (familyClass_addPoint hP hW h T F x))).trans ((mul_assoc _ _ _).trans
        (congrArg (_ * ·) (List.prod_cons).symm))

/-- The universal classes are units. -/
theorem isUnit_universalClass (hP : HasPoincareLaws L a m P)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (x : W ⟶ schemeDeRham X) : IsUnit (universalClass hW L h x) :=
  familyClass_abelJacobi hP hW h x ▸
    (hP.1.pullback (Prestack.prod.lift h (x ≫ ClassicalPrestack.deRhamMap a))).isUnit_toSkeleton hW

/-- **The eigen property along modifications**: if two families of line bundles become isomorphic
after the points `l'` are added to the second and `l` to the first, their classes differ by the
universal local systems at `l` over those at `l'`. -/
theorem familyClass_mul_prod_eq (hP : HasPoincareLaws L a m P)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
    (T : W ⟶ Y.deRham) {F G : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {l l' : List (Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)}
    (α : addPoints a m G l' ⟶ addPoints a m F l) :
    familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap G) *
        (l'.map fun x => universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap x)).prod =
      familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap F) *
        (l.map fun x => universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap x)).prod := by
  rw [← familyClass_addPoints hP hW h T G l', ← familyClass_addPoints hP hW h T F l]
  exact familyClass_deRhamMap_eq hW h T α

end LanglandsTheory

end
