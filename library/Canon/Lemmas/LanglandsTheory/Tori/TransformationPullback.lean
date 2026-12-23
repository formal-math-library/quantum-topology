import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Pullback of D-modules along a transformation of morphisms of prestacks in groupoids

A transformation, constant on algebras, between two morphisms of prestacks in groupoids gives a
homotopy of the maps of de Rham prestacks, hence a transformation of pullbacks of D-modules.
Where its image under a further morphism is an element of the centre, its component at a sheaf
pulled back from there is the action of that element.

## Main definitions and results

* `LanglandsTheory.transformationHomotopy`: the homotopy, with its two ends.
* `LanglandsTheory.pullbackHomotopy_transformationHomotopy_edge`: its components at pullbacks.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry InfinityCat

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}
  {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (ν : F.toFunctor ⟶ G.toFunctor)

/-- The transformation as a functor of a parameter and a point. -/
def transformationFunctor : Fin 2 × X.obj ⥤ Y.obj :=
  Functor.uncurry.obj (ComposableArrows.mk₁ ν)

/-- A chain of parameters and a chain of points give a chain of their values. -/
def transformationMove {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u + 1}).obj d)
    (x : X.points.obj d) : Y.points.obj d :=
  Functor.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv s)).toFunctor x ⋙
    transformationFunctor ν

variable (hν : transformationFunctor ν ⋙ Y.p = CategoryTheory.Prod.snd _ _ ⋙ X.p)

include hν in
theorem transformationMove_pointsProjection {d : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u + 1}).obj d) (x : X.points.obj d) :
    Y.pointsProjection.app d (transformationMove ν s x) = X.pointsProjection.app d x :=
  congrArg (Functor.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv s)).toFunctor x ⋙ ·) hν

/-- The homotopy of the points of the de Rham prestacks. -/
def transformationHomotopy : X.deRham.points ⊗ Δ[1] ⟶ Y.deRham.points where
  app d := ↾fun z =>
    (⟨(transformationMove ν z.2 z.1.1.1, z.1.1.2),
      (transformationMove_pointsProjection ν hν _ _).trans z.1.2⟩ : Y.deRham.points.obj d)
  naturality {d d'} g := by
    ext z
    refine Subtype.ext (Prod.ext ?_ rfl)
    rfl

/-- The homotopy is over the algebras. -/
theorem transformationHomotopy_proj :
    transformationHomotopy ν hν ≫ Y.deRham.proj = fst _ _ ≫ X.deRham.proj :=
  rfl

/-- At a constant parameter the transformation is the morphism there. -/
theorem transformationMove_const {d : SimplexCategoryᵒᵖ} (i : Fin 2) (x : X.points.obj d)
    (H : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (hH : (ComposableArrows.mk₁ ν).obj i = H.toFunctor) :
    transformationMove ν ((Δ[1] : SSet.{u + 1}).map (d.unop.const _ 0).op
      (stdSimplex.obj₀Equiv.symm i)) x = (ClassicalPrestack.pointsMap H).app d x := by
  change Functor.prod' ((CategoryTheory.Functor.const _).obj i) x ⋙ transformationFunctor ν =
    x ⋙ H.toFunctor
  rw [← hH]
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b m => heq_of_eq ?_
  change ((ComposableArrows.mk₁ ν).map (𝟙 i)).app _ ≫ _ = _
  rw [(ComposableArrows.mk₁ ν).map_id]
  exact Category.id_comp _

/-- At a parameter the homotopy is the map of de Rham prestacks of the morphism there. -/
theorem lift_const_transformationHomotopy (i : Fin 2)
    (H : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (hH : (ComposableArrows.mk₁ ν).obj i = H.toFunctor) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ transformationHomotopy ν hν =
      Prestack.Hom.points (ClassicalPrestack.deRhamMap H) := by
  ext d z
  exact Subtype.ext (Prod.ext (transformationMove_const ν i z.1.1 H hH) rfl)

variable [Algebra ℚ k]

/-- The pullbacks along the two ends. -/
theorem ι₀_pullbackHomotopy_transformationHomotopy :
    ι₀ ≫ Prestack.pullbackHomotopy (transformationHomotopy ν hν)
        (transformationHomotopy_proj ν hν) =
      Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F) :=
  Prestack.lift_const_pullbackHomotopy _ _ (transformationHomotopy_proj ν hν) _
    (lift_const_transformationHomotopy ν hν 0 F rfl)

/-- The pullback along the end. -/
theorem ι₁_pullbackHomotopy_transformationHomotopy :
    ι₁ ≫ Prestack.pullbackHomotopy (transformationHomotopy ν hν)
        (transformationHomotopy_proj ν hν) =
      Prestack.underlyingPullback (ClassicalPrestack.deRhamMap G) :=
  Prestack.lift_const_pullbackHomotopy _ _ (transformationHomotopy_proj ν hν) _
    (lift_const_transformationHomotopy ν hν 1 G rfl)

/-- **At a sheaf pulled back along a morphism that takes the transformation to an element of the
centre the component is the action of the element.** -/
theorem pullbackHomotopy_transformationHomotopy_edge (π : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (β : Z.baseCenter) (K : X.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (hΦ : transformationFunctor ν ⋙ π.toFunctor =
      (ComposableArrows.mk₁ (C := SingleObj Z.baseCenter) (X₀ := SingleObj.star _)
        (X₁ := SingleObj.star _) β).prod K.toFunctor ⋙ Z.centreFunctor)
    (b : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    SSet.yonedaEquiv
        (lift (SSet.const ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap π)).app _ b))
          (𝟙 Δ[1]) ≫ Prestack.pullbackHomotopy (transformationHomotopy ν hν)
            (transformationHomotopy_proj ν hν)) =
      (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap K)).app _
        (MonoidAction.actEdge Z.centreAction Z.lift_basePoint_centreAction β b).edge := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ =>
    NFin.{u + 1}.map r.op b.1.1.2) (Subsingleton.elim _ _))))
  apply Functor.HomObj.ext
  funext m f
  ext z
  refine congrArg₂ (fun g y => b.1.1.1.app m g y) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl))
  change Functor.prod' _ _ ⋙ (transformationFunctor ν ⋙ π.toFunctor) = _
  rw [hΦ]
  rfl

end LanglandsTheory

end
