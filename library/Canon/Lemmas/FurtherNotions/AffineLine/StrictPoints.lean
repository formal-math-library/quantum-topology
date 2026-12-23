import Canon.InfinityFoundations.Yoneda.ClassifiedFibration
import Canon.Lemmas.InfinityCat.RelativeNerveArrowsFibre
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.SpacesPointsComposition
import Canon.Lemmas.FurtherNotions.AffineLine.UnderFibre

/-!
# The points of a strict diagram of spaces

A functor `T` to Kan complexes gives a functor of infinity-categories to spaces.  The points of the
values of `T` are the arrows from the point to them, so the relative nerve of `T` maps to pointed
spaces, and every value is weakly the fibre over it.

## Main definitions and results

* `FurtherNotions.pointArrows T`: the points of the values, as strict arrows.
* `FurtherNotions.pointsMap T`: the map from the relative nerve.
* `FurtherNotions.isWeakEquivalence_pointsMap`: it is a weak equivalence to the fibres.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat CoherentNerve InfinityFoundations
open FurtherTheory.AnimatedEquivalence (bottomFamily)
open InfinityCat.Monadicity (valueIncl)
open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

/-- Kan complexes. -/
abbrev Spaces : Type (u + 1) := ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y

/-- The space with one point. -/
abbrev onePoint : Spaces.{u} := kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩

/-- The simplices of a simplicial set, as simplices of maps from the point. -/
def pointSimplices (X : SSet.{u}) : X ⟶ sHom (Δ[0] : SSet.{u}) X where
  app _ := ↾fun x => pointSimplex x
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => (pointSimplex_map θ x).symm

instance isIso_pointSimplices (X : SSet.{u}) : IsIso (pointSimplices X) := by
  have (c : SimplexCategoryᵒᵖ) : Unique ((Δ[0] : SSet.{u}).obj c) := stdSimplex.objEquiv.unique
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun d => (isIso_iff_bijective _).2 ⟨fun x y h =>
    (pointValue_pointSimplex x).symm.trans ((congrArg pointValue h).trans
      (pointValue_pointSimplex y)), fun w => ⟨pointValue w, pointSimplex_pointValue w⟩⟩

/-- The point is the vertex of the space with one point. -/
theorem vertexOf_onePoint : vertexOf onePoint.{u} = kanComplexNerve.point :=
  SpacesPoint.vertex_ext _ _ rfl

variable {I : Type (u + 1)} [SmallCategory I]

/-- A constant diagram gives a constant map. -/
theorem nerveToCoherent_const (X : Spaces.{u}) :
    nerveToCoherent ((Functor.const I).obj X) = SSet.const (vertexOf X) :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ =>
    enrichedFunctor_ext_of_sigma fun ⟨_⟩ ⟨_⟩ d w =>
      (congrArg (fun z => (⟨X, X, z⟩ : Σ X Y : Spaces.{u}, (sHom X Y).obj d))
        (constSimplex_id X d)).trans (vertexOf_sigma X _ _
          (Chains.push (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).symm

variable (T : I ⥤ Spaces.{u})

/-- The values of a diagram of Kan complexes, one universe up. -/
abbrev liftedValues : I ⥤ SSet.{u + 1} :=
  T ⋙ ObjectProperty.ι _ ⋙ SSet.uliftFunctor.{u + 1, u}

/-- The points of the values, as strict arrows from the point. -/
def pointArrows : StrictArrows ((Functor.const I).obj onePoint) T (liftedValues T) where
  app i := SSet.uliftFunctor.{u + 1, u}.map (pointSimplices (T.obj i).obj)
  natural {i j} g d x := by
    refine (congrArg (sComp · _) (constSimplex_id onePoint d)).trans ((sId_comp _).trans ?_)
    refine Functor.functorHom_ext fun c θ => ?_
    ext z
    exact ConcreteCategory.congr_hom ((T.map g).hom.naturality θ).symm x.down

/-- The diagram, as a functor of infinity-categories to spaces. -/
abbrev spacesMap : nerve I ⟶ kanComplexNerve.{u} := nerveToCoherent T

/-- The arrows of the points start at the point. -/
theorem ι₀_cylinder_pointArrows :
    ι₀ ≫ (β_ _ _).hom ≫ (pointArrows T).cylinder = SSet.const kanComplexNerve.point := by
  refine Eq.trans ?_ ((pointArrows T).lift_zero_cylinder.trans ?_)
  · rw [← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  · rw [nerveToCoherent_const, comp_const, vertexOf_onePoint]

/-- The arrows of the points end at the values. -/
theorem ι₁_cylinder_pointArrows :
    ι₁ ≫ (β_ _ _).hom ≫ (pointArrows T).cylinder = relativeNerve.proj _ ≫ spacesMap T := by
  refine Eq.trans ?_ (pointArrows T).lift_one_cylinder
  rw [← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- **The points of the values of a strict diagram, as pointed spaces.** -/
def pointsMap : relativeNerve (liftedValues T) ⟶ altSliceUnder kanComplexNerve.point.{u} :=
  altSliceUnder.mk _ (ι₀_cylinder_pointArrows T)

/-- The points lie over the values. -/
theorem pointsMap_projection :
    pointsMap T ≫ pointedSpacesProjection = relativeNerve.proj _ ≫ spacesMap T :=
  (altSliceUnder.mk_forget _ _).trans (ι₁_cylinder_pointArrows T)

/-- **The points of a value are weakly the fibre of pointed spaces over it.** -/
theorem isWeakEquivalence_pointsMap (i : I) {z : kanComplexNerve.{u} _⦋0⦌}
    (hz : vertexOf (T.obj i) = z)
    (w : (valueIncl _ i ≫ pointsMap T) ≫ pointedSpacesProjection = stdSimplex.isTerminalObj₀.from
      _ ≫ SSet.const z) :
    HigherCat.IsWeakEquivalence (pullback.lift (valueIncl _ i ≫ pointsMap T) _ w :
      (liftedValues T).obj i ⟶ underFibre kanComplexNerve.point z) := by
  have (X Y : Spaces.{u}) : KanComplex (sHom X Y) :=
    have : KanComplex Y.obj := Y.property
    inferInstanceAs (KanComplex ((ihom X.obj).obj Y.obj))
  let L := (liftedValues T).obj i
  let G : L ⊗ Δ[1] ⟶ kanComplexNerve.{u} :=
    valueIncl _ i ▷ Δ[1] ≫ (β_ _ _).hom ≫ (pointArrows T).cylinder
  have hG : bottomFamily ((pointArrows T).app i) = G := by
    refine ((pointArrows T).nerveMap_eq_cylinder_value i _).trans
      (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have h₀ : ι₀ ≫ G = SSet.const kanComplexNerve.point := by
    rw [ι₀_comp_assoc, ι₀_cylinder_pointArrows, comp_const]
  have h₁ : ι₁ ≫ G = SSet.const z := by
    rw [ι₁_comp_assoc, ι₁_cylinder_pointArrows, ← Category.assoc, Monadicity.valueIncl_proj,
      const_comp, nerveToCoherent_objVertex, hz]
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
    (isWeakEquivalence_toUnderFibre vertexOf_onePoint hz ((pointArrows T).app i)
      (@HigherCat.isWeakEquivalence_of_isIso _ _ _ (inferInstanceAs
        (IsIso (SSet.uliftFunctor.{u + 1, u}.map (pointSimplices (T.obj i).obj))))) G hG h₀ h₁)
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (pullback.lift_fst _ _ _).trans
    ((altSliceUnder.comp_mk _ _ _).symm.trans (pullback.lift_fst _ _ _).symm)

end FurtherNotions
