import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.LiftedPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints

/-!
# Crystals on the de Rham prestack of a scheme as sections over its classical points

The de Rham prestack of a scheme on ordinary algebras has, over the resolutions of algebras of
finite type, exactly the classical points of the scheme.  So restriction of crystals to these
points is an equivalence, strictly natural in the scheme; for the spectrum of a smooth algebra
one may take the points of the algebra over algebras of finite type.

## Main definitions and results

* `DerivedGeometry.ReductionPoint.toSchemeDeRhamPoints X`, with
  `toSchemeDeRhamPoints_algebra` and `toSchemeDeRhamPoints_natural`;
* `DerivedGeometry.ReductionPoint.isEquivalence_restrict_schemeDeRham`;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.isEquivalence_restrict_schemeDeRham`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry
open LanglandsStatement (schemeDeRham)

noncomputable section

namespace DerivedGeometry

open DeRhamLine (finiteTypeAlgebras finiteTypeEmbedding)

/-- A square of categories over the points of presheaves, as a square of their simplicial sets of
points. -/
theorem nerveMap_pointsMap {k : Type u} [CommRing k] {F F' : CommAlgCat.{u} k ⥤ Type u}
    (α : F ⟶ F') {D D' : Type (u + 1)} [Category.{u} D] [Category.{u} D'] {m : D ⥤ D'}
    {a : D ⥤ F.Elements} {b : D' ⥤ F'.Elements} (h : m ⋙ b = a ⋙ CategoryOfElements.map α) :
    nerveMap m ≫ (nerveMap b : nerve D' ⟶ (ClassicalPrestack.ofFunctor F').points) =
      (nerveMap a : nerve D ⟶ (ClassicalPrestack.ofFunctor F).points) ≫
        ClassicalPrestack.pointsMap (ClassicalPrestack.ofFunctorMap α) :=
  congrArg (fun c ↦ (nerveMap c : nerve D ⟶ (ClassicalPrestack.ofFunctor F').points)) h

/-- Algebras of points of a presheaf, as a map of simplicial sets. -/
theorem nerveMap_pointsProjection {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u}
    {D D' : Type (u + 1)} [Category.{u} D] [Category.{u} D'] {a : D ⥤ F.Elements} {b : D ⥤ D'}
    {r : D' ⥤ CommAlgCat.{u} k} (h : a ⋙ CategoryOfElements.π F = b ⋙ r) :
    (nerveMap a : nerve D ⟶ (ClassicalPrestack.ofFunctor F).points) ≫
      (ClassicalPrestack.ofFunctor F).pointsProjection = nerveMap b ≫ nerveMap r :=
  congrArg (fun c ↦ nerveMap c) h

namespace ReductionPoint

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- The prestack in sets of the points of a scheme on ordinary algebras. -/
abbrev schemePointsPrestack : ClassicalPrestack.{u} k :=
  ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)

/-- The point of the scheme of a dg point of its de Rham prestack. -/
def schemePointOfDgPoint :
    (Prestack.dgPoints (schemeDeRham X) : SSet.{u + 1}) ⟶ (schemePointsPrestack X).points :=
  ((Prestack.dgPoints (schemeDeRham X)).ι ≫ fst _ _) ≫
    (fibreProduct (schemePointsPrestack X).pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
      fst _ _

omit [CharZero k] in
/-- A dg point of the de Rham prestack is a point of the scheme in the reduced components. -/
theorem isPullback_schemePointOfDgPoint :
    IsPullback (schemePointOfDgPoint X) (Prestack.dgPoints.algebra (schemeDeRham X))
      (schemePointsPrestack X).pointsProjection (ClosedSupport.dgReducedPiZero k) :=
  (Prestack.isPullback_dgPoints (schemePointsPrestack X).deRham).paste_horiz
    (isPullback_fibreProduct (schemePointsPrestack X).pointsProjection
      (animatedAlgebras.reducedPiZero k))

/-- The point of the scheme of a classical point lies over the reduced components of the
resolution. -/
theorem toSchemePoint_algebra :
    nerveMap (toSchemePoint X) ≫ (schemePointsPrestack X).pointsProjection =
      (nerveMap (forget X) ≫ resolvedPoints k) ≫ ClosedSupport.dgReducedPiZero k := by
  have key : ∀ {B D D' : Type (u + 1)} [Category.{u} B] [Category.{u} D] [Category.{u} D']
      (S : B ⥤ D) (R : D ⥤ D') (F : D' ⥤ Type u) {G : B ⥤ Type u} (α : G ⟶ (S ⋙ R) ⋙ F),
      (CategoryOfElements.map α ⋙ elementsBaseMap (S ⋙ R) F) ⋙ CategoryOfElements.π F =
        (CategoryOfElements.π G ⋙ S) ⋙ R := fun _ _ _ _ _ => rfl
  rw [Category.assoc, resolvedPoints_reducedPiZero]
  exact nerveMap_pointsProjection (key _ _ _ _)

/-- Classical points as dg points of the de Rham prestack of the scheme. -/
def toSchemeDeRhamPoints :
    nerve (ReductionPoint X) ⟶ (Prestack.dgPoints (schemeDeRham X) : SSet.{u + 1}) :=
  (isPullback_schemePointOfDgPoint X).lift (nerveMap (toSchemePoint X))
    (nerveMap (forget X) ≫ resolvedPoints k) (toSchemePoint_algebra X)

/-- Their algebras are the resolved algebras. -/
theorem toSchemeDeRhamPoints_algebra :
    toSchemeDeRhamPoints X ≫ Prestack.dgPoints.algebra (schemeDeRham X) =
      nerveMap (forget X) ≫ resolvedPoints k :=
  (isPullback_schemePointOfDgPoint X).lift_snd _ _ _

/-- Their points of the scheme are the given ones. -/
theorem toSchemeDeRhamPoints_point :
    toSchemeDeRhamPoints X ≫ schemePointOfDgPoint X = nerveMap (toSchemePoint X) :=
  (isPullback_schemePointOfDgPoint X).lift_fst _ _ _

variable {X}

/-- The map of de Rham prestacks of a map of schemes. -/
abbrev schemeDeRhamPrestackMap {X' : Over (Spec (CommRingCat.of k))} (f : X ⟶ X') :
    schemeDeRham X ⟶ schemeDeRham X' :=
  ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f))

/-- The dg points are natural in the scheme. -/
theorem toSchemeDeRhamPoints_natural {X' : Over (Spec (CommRingCat.of k))} (f : X ⟶ X') :
    nerveMap (map f) ≫ toSchemeDeRhamPoints X' =
      toSchemeDeRhamPoints X ≫ Prestack.dgPointsMap (schemeDeRhamPrestackMap f) := by
  have h : Prestack.dgPointsMap (schemeDeRhamPrestackMap f) ≫
        schemePointOfDgPoint X' = schemePointOfDgPoint X ≫
          ClassicalPrestack.pointsMap
            (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)) := by
    ext d x
    rfl
  refine (isPullback_schemePointOfDgPoint X').hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, toSchemeDeRhamPoints_point, h,
      reassoc_of% (toSchemeDeRhamPoints_point X)]
    exact nerveMap_pointsMap _ (map_toSchemePoint f)
  · rw [Category.assoc, toSchemeDeRhamPoints_algebra, Category.assoc, Prestack.dgPointsMap_algebra,
      toSchemeDeRhamPoints_algebra]
    rfl

variable (X)

/-- A classical point as a point of the de Rham prestack over a resolved algebra. -/
theorem range_toSchemeRestricted_le :
    Subcomplex.range (lift
        (toSchemeDeRhamPoints X ≫ (Prestack.dgPoints (schemeDeRham X)).ι ≫ fst _ _)
        (nerveMap (CategoryOfElements.π _) :
          nerve (ReductionPoint X) ⟶ nerve (finiteTypeAlgebras k).FullSubcategory)) ≤
      Prestack.restrictedPoints (schemeDeRham X) (resolvedEmbedding k) := by
  rintro d _ ⟨x, rfl⟩
  refine ((toSchemeDeRhamPoints X).app d x).2.trans ?_
  exact congrArg ((toAnimated k).app d)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toSchemeDeRhamPoints_algebra X) d) x)

/-- The classical points as points of the de Rham prestack over the resolved algebras. -/
def toSchemeRestricted : nerve (ReductionPoint X) ⟶
    (Prestack.restrictedPoints (schemeDeRham X) (resolvedEmbedding k) : SSet.{u + 1}) :=
  Subcomplex.lift _ (range_toSchemeRestricted_le X)

/-- They are all the points there. -/
theorem isIso_toSchemeRestricted : IsIso (toSchemeRestricted X) := by
  have h := (isPullback_fibreProduct (schemeDeRham X).proj (resolvedEmbedding k)).paste_horiz
    (isPullback_fibreProduct (schemePointsPrestack X).pointsProjection
      (animatedAlgebras.reducedPiZero k))
  rw [resolvedEmbedding_reducedPiZero] at h
  have key : toSchemeRestricted X = ((isPullback_toSchemePoint X).isoIsPullback _ _ h).hom :=
    h.hom_ext
      ((toSchemeDeRhamPoints_point X).trans (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm)
      (((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)).trans
        (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm)
  rw [key]
  exact Iso.isIso_hom _

/-- The classical points are, up to equivalence, the points of the de Rham prestack of the scheme
over the algebras of finite type. -/
theorem exists_equivalence_schemeRestrictedPoints :
    ∃ θ : nerve (ReductionPoint X) ⟶
        (Prestack.restrictedPoints (schemeDeRham X) (finiteTypeEmbedding k) : SSet.{u + 1}),
      InfinityCat.IsEquivalence θ ∧
        AreNaturallyEquivalent (θ ≫ Prestack.restrictedPoints.point _ _)
          (toSchemeDeRhamPoints X ≫ (Prestack.dgPoints (schemeDeRham X)).ι ≫ fst _ _) := by
  have := animatedAlgebras.quasicategory k
  have hi : AreNaturallyEquivalent (resolvedEmbedding k) (finiteTypeEmbedding k) :=
    (areNaturallyEquivalent_resolvedPoints_toAnimated k).comp_left
      (nerveMap (finiteTypeAlgebras k).ι)
  obtain ⟨G, h₀, h₁, hG⟩ := hi
  have hl : ∀ i : (nerve (finiteTypeAlgebras k).FullSubcategory : SSet.{u + 1}) ⟶
      animatedAlgebras k, leftFibrations (Prestack.restrictedPoints.base (schemeDeRham X) i) :=
    fun i => MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct (schemeDeRham X).proj i) (schemeDeRham X).property
  obtain ⟨e, he, hea⟩ := leftFibrations.exists_isEquivalenceOver_of_invertibleTransformation
    (schemeDeRham X).property G h₀ h₁ hG
    (show IsPullback (Prestack.restrictedPoints.point (schemeDeRham X) (resolvedEmbedding k))
        (Prestack.restrictedPoints.base _ _) (schemeDeRham X).proj (resolvedEmbedding k) from
      isPullback_fibreProduct _ _)
    (show IsPullback (Prestack.restrictedPoints.point (schemeDeRham X) (finiteTypeEmbedding k))
        (Prestack.restrictedPoints.base _ _) (schemeDeRham X).proj (finiteTypeEmbedding k) from
      isPullback_fibreProduct _ _)
  have := (hl (resolvedEmbedding k)).innerFibration
  have := (hl (finiteTypeEmbedding k)).innerFibration
  have := quasicategory_of_innerFibration
    (Prestack.restrictedPoints.base (schemeDeRham X) (resolvedEmbedding k))
  have := quasicategory_of_innerFibration
    (Prestack.restrictedPoints.base (schemeDeRham X) (finiteTypeEmbedding k))
  have : InnerFibration (schemeDeRham X).proj := (schemeDeRham X).property.innerFibration
  have : Quasicategory (schemeDeRham X).points :=
    quasicategory_of_innerFibration (schemeDeRham X).proj
  have := isIso_toSchemeRestricted X
  refine ⟨toSchemeRestricted X ≫ e,
    (InfinityCat.isEquivalence_of_isIso (toSchemeRestricted X)).comp he.isEquivalence, ?_⟩
  rw [show toSchemeDeRhamPoints X ≫ (Prestack.dgPoints (schemeDeRham X)).ι ≫ fst _ _ =
      toSchemeRestricted X ≫
        Prestack.restrictedPoints.point (schemeDeRham X) (resolvedEmbedding k) from
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)).symm, Category.assoc]
  exact (hea.comp_left (toSchemeRestricted X)).symm

/-- **Crystals on the de Rham prestack of a scheme are the sections over its classical points.** -/
theorem isEquivalence_restrict_schemeDeRham [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (schemeDeRham X) ▷ NFin.{u + 1}) (toSchemeDeRhamPoints X)) := by
  obtain ⟨θ, hθ, h⟩ := exists_equivalence_schemeRestrictedPoints X
  exact DeRhamLine.isEquivalence_restrict_of_model hT
    (LanglandsStatement.isUniversalMapTo_restrictedPoints_schemeDeRham hT X) hθ h

end ReductionPoint

namespace SmoothCrystals.ClassicalPoint

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  {X : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X)

/-- The dg points of the points of finite type of the algebra have the standard models as their
algebras. -/
theorem toSchemeDeRhamPoints_algebra :
    (nerveMap (toReductionPoint p) ≫ ReductionPoint.toSchemeDeRhamPoints X) ≫
        Prestack.dgPoints.algebra (schemeDeRham X) =
      nerveMap (finiteTypePoints k R).ι ≫ (PointModels.standard k R).pointAlgebras := by
  rw [Category.assoc, ReductionPoint.toSchemeDeRhamPoints_algebra,
    nerveMap_toReductionPoint_forget]

/-- **Crystals on the de Rham prestack of a smooth affine scheme are the sections over the points
of finite type of its algebra.** -/
theorem isEquivalence_restrict_schemeDeRham [Algebra.Smooth k R] [IsIso p]
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (schemeDeRham X) ▷ NFin.{u + 1})
      (nerveMap (toReductionPoint p) ≫ ReductionPoint.toSchemeDeRhamPoints X)) := by
  have := isEquivalence_toReductionPoint p
  obtain ⟨θ, hθ, h⟩ := ReductionPoint.exists_equivalence_schemeRestrictedPoints X
  refine DeRhamLine.isEquivalence_restrict_of_model hT
    (LanglandsStatement.isUniversalMapTo_restrictedPoints_schemeDeRham hT X)
    ((InfinityCat.isEquivalence_nerveMap_of_isEquivalence (toReductionPoint p)).comp hθ) ?_
  rw [Category.assoc, Category.assoc]
  exact h.comp_left _

end SmoothCrystals.ClassicalPoint

end DerivedGeometry

end
