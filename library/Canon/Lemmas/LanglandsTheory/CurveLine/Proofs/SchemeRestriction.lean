import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.Restriction
import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalModules
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints

/-!
# Crystals on a scheme are seen at its points of finite type

The de Rham prestack of the functor of points of a scheme receives universally its points over
algebras of finite type, and over their resolutions these are the algebras of finite type with a
point of the scheme in their reductions.  So restriction of crystals to these is an equivalence.

## Main results

* `DerivedGeometry.Prestack.exists_equivalence_restrictedPoints_of_areNaturallyEquivalent`.
* `LanglandsTheory.CrystalPoint.ofReductionPoint`: the points.
* `LanglandsTheory.CrystalPoint.isEquivalence_restrict_ofReductionPoint`: restriction.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry DerivedGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Points restricted along naturally equivalent diagrams of animated algebras are equivalent,
compatibly with their points. -/
theorem exists_equivalence_restrictedPoints_of_areNaturallyEquivalent (D : Prestack k)
    {N : SSet.{u + 1}} [Quasicategory N] {i i' : N ⟶ animatedAlgebras k}
    (hi : AreNaturallyEquivalent i i') :
    ∃ e : (restrictedPoints D i : SSet.{u + 1}) ⟶ restrictedPoints D i',
      InfinityCat.IsEquivalence e ∧
        AreNaturallyEquivalent (e ≫ restrictedPoints.point D i') (restrictedPoints.point D i) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, h₀, h₁, hG⟩ := hi
  have hl : ∀ i : N ⟶ animatedAlgebras k, leftFibrations (restrictedPoints.base D i) :=
    fun i => MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct D.proj i) D.property
  obtain ⟨e, he, hea⟩ := leftFibrations.exists_isEquivalenceOver_of_invertibleTransformation
    D.property G h₀ h₁ hG
    (show IsPullback (restrictedPoints.point D i) (restrictedPoints.base _ _) D.proj i from
      isPullback_fibreProduct _ _)
    (show IsPullback (restrictedPoints.point D i') (restrictedPoints.base _ _) D.proj i' from
      isPullback_fibreProduct _ _)
  have := (hl i).innerFibration
  have := (hl i').innerFibration
  have := quasicategory_of_innerFibration (restrictedPoints.base D i)
  have := quasicategory_of_innerFibration (restrictedPoints.base D i')
  have : InnerFibration D.proj := D.property.innerFibration
  have : Quasicategory D.points := quasicategory_of_innerFibration D.proj
  exact ⟨e, he.isEquivalence, hea.symm⟩

end DerivedGeometry.Prestack

namespace LanglandsTheory.CrystalPoint

open DeRhamLine (finiteTypeAlgebras finiteTypeEmbedding)
open ReductionPoint (resolvedEmbedding)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- The functor of points of a scheme, as a prestack in groupoids. -/
abbrev schemePrestack : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)

/-- The reduction of the resolution is that of the algebra. -/
private theorem obj_toSchemePoint (z : ReductionPoint X) :
    (schemePrestack X).p.obj ((ReductionPoint.toSchemePoint X).obj z) =
      (resolvedReduction k).obj z.1.obj :=
  rfl

/-- So it is for maps. -/
private theorem map_toSchemePoint {z w : ReductionPoint X} (f : z ⟶ w) :
    (schemePrestack X).p.map ((ReductionPoint.toSchemePoint X).map f) =
      eqToHom (obj_toSchemePoint X z) ≫
        (resolvedReduction k).map ((ReductionPoint.forget X).map f) ≫
          eqToHom (obj_toSchemePoint X w).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An algebra of finite type with a point of the scheme in its reduction, as a point. -/
def ofReductionPoint : ReductionPoint X ⥤ CrystalPoint (schemePrestack X) where
  obj z := ⟨z.1.obj, (ReductionPoint.toSchemePoint X).obj z, obj_toSchemePoint X z⟩
  map f := ⟨(ReductionPoint.forget X).map f, (ReductionPoint.toSchemePoint X).map f,
    map_toSchemePoint X f⟩
  map_id z := Hom.ext ((ReductionPoint.forget X).map_id z)
    ((ReductionPoint.toSchemePoint X).map_id z)
  map_comp f g := Hom.ext ((ReductionPoint.forget X).map_comp f g)
    ((ReductionPoint.toSchemePoint X).map_comp f g)

/-- The algebras are those of the points. -/
theorem ofReductionPoint_toAlgebra :
    ofReductionPoint X ⋙ toAlgebra (schemePrestack X) = ReductionPoint.forget X :=
  rfl

/-- These points, as dg points of the de Rham prestack. -/
abbrev finiteTypePoints :
    nerve (ReductionPoint X) ⟶ (Prestack.dgPoints (schemePrestack X).deRham : SSet.{u + 1}) :=
  nerveMap (ofReductionPoint X) ≫ toDgPoints (schemePrestack X)

/-- Their points in the de Rham prestack lie over the resolved algebras. -/
theorem finiteTypePoints_proj :
    (nerveMap (ofReductionPoint X) ≫ toDeRham (schemePrestack X)) ≫
        (schemePrestack X).deRham.proj =
      (nerveMap (CategoryOfElements.π _) :
          nerve (ReductionPoint X) ⟶ nerve (finiteTypeAlgebras k).FullSubcategory) ≫
        resolvedEmbedding k := by
  rw [Category.assoc, toDeRham_proj]
  rfl

/-- These points, as points over the resolved algebras of finite type. -/
def toRestricted : nerve (ReductionPoint X) ⟶
    (Prestack.restrictedPoints (schemePrestack X).deRham (resolvedEmbedding k) : SSet.{u + 1}) :=
  (isPullback_fibreProduct (schemePrestack X).deRham.proj (resolvedEmbedding k)).lift _ _
    (finiteTypePoints_proj X)

/-- The points below are those of the dg points. -/
theorem toRestricted_point :
    toRestricted X ≫ Prestack.restrictedPoints.point _ (resolvedEmbedding k) =
      finiteTypePoints X ≫ (Prestack.dgPoints (schemePrestack X).deRham).ι ≫ fst _ _ := by
  rw [Category.assoc, ← Category.assoc (toDgPoints (schemePrestack X))]
  exact ((isPullback_fibreProduct _ _).lift_fst _ _ _).trans (congrArg (nerveMap _ ≫ ·)
    ((Prestack.isPullback_dgPoints (schemePrestack X).deRham).lift_fst _ _ _).symm)

/-- Over the resolved algebras they are all the points. -/
theorem isIso_toRestricted : IsIso (toRestricted X) := by
  have h := (isPullback_fibreProduct (schemePrestack X).deRham.proj
    (resolvedEmbedding k)).paste_horiz (isPullback_fibreProduct (schemePrestack X).pointsProjection
      (animatedAlgebras.reducedPiZero k))
  rw [ReductionPoint.resolvedEmbedding_reducedPiZero] at h
  have h' := ReductionPoint.isPullback_toSchemePoint X
  suffices toRestricted X = (h'.isoIsPullback _ _ h).hom from this ▸ Iso.isIso_hom _
  refine h.hom_ext ?_ ?_
  · refine Eq.trans ?_ (IsPullback.isoIsPullback_hom_fst _ _ h' h).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((isPullback_fibreProduct _ _).lift_fst _ _ (finiteTypePoints_proj X))).trans ?_)
    exact congrArg (nerveMap (ofReductionPoint X) ≫ ·)
      ((isPullback_fibreProduct _ _).lift_fst _ _ (nerveMap_toPoint_proj _))
  · refine Eq.trans ?_ (IsPullback.isoIsPullback_hom_snd _ _ h' h).symm
    exact (isPullback_fibreProduct _ _).lift_snd _ _ (finiteTypePoints_proj X)

/-- **Crystals on a scheme are seen at its points of finite type.** -/
theorem isEquivalence_restrict_ofReductionPoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (schemePrestack X).deRham ▷ NFin.{u + 1})
      (finiteTypePoints X)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he, hea⟩ := Prestack.exists_equivalence_restrictedPoints_of_areNaturallyEquivalent
    (schemePrestack X).deRham
    (show AreNaturallyEquivalent (resolvedEmbedding k) (finiteTypeEmbedding k) from
      (areNaturallyEquivalent_resolvedPoints_toAnimated k).comp_left
        (nerveMap (finiteTypeAlgebras k).ι))
  have := isIso_toRestricted X
  have : Quasicategory (nerve (ReductionPoint X) : SSet.{u + 1}) := inferInstance
  refine DeRhamLine.isEquivalence_restrict_of_model hT
    (LanglandsStatement.isUniversalMapTo_restrictedPoints_schemeDeRham hT X)
    (θ := toRestricted X ≫ e)
    ((InfinityCat.isEquivalence_of_isIso (toRestricted X)).comp he) ?_
  have h' := hea.comp_left (toRestricted X)
  rw [toRestricted_point, ← Category.assoc] at h'
  exact h'

end LanglandsTheory.CrystalPoint

end
