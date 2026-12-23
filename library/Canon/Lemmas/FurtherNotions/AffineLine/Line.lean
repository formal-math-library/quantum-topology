import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.Yoneda
import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.FurtherNotions.AffineLine.StrictPoints

/-!
# The affine line

The affine line is the prestack whose points over an animated algebra are the elements of the
algebra.  Over simplicial algebras its points are weakly the relative nerve of the elements.

## Main definitions and results

* `FurtherNotions.affineLine k`: the affine line.
* `FurtherNotions.linePoint x`: the point of the line that an element of an algebra gives.
* `FurtherNotions.elementsMap k`: elements of simplicial algebras are points of the line.
* `FurtherNotions.isWeakEquivalence_elementsFibre`: over each algebra these are weakly all the points.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat CoherentNerve DerivedGeometry InfinityFoundations
open FurtherTheory.AnimatedEquivalence (animatedValue)
open InfinityCat.Monadicity (valueIncl)
open InfinityCat.RelativeLocalization (nerveDownIso)
open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

variable (k : Type u) [CommRing k]

/-- The elements of simplicial algebras, as spaces. -/
def elements : SimplicialObject (CommAlgCat.{u} k) ⥤ Spaces.{u} :=
  simplicialPoints k ⋙ (evaluation _ _).obj (op ⟨1⟩)

/-- The elements of a simplicial algebra are the value of its animated algebra at one variable. -/
theorem ofSimplicialAlgebraFunctor_animatedValue :
    animatedAlgebras.ofSimplicialAlgebraFunctor k ≫ animatedValue k ⟨1⟩ =
      nerveMap (elements k) ≫ CoherentNerve.ofNerve Spaces.{u} := by
  have h : animatedAlgebras.ofSimplicialAlgebraFunctor k ≫ animatedValue k ⟨1⟩ =
      lift (SSet.const (opVertex (⟨1⟩ : PolynomialAlgebraCat k))) (𝟙 _) ≫
        simplicialPointsMap k := by
    have e : animatedAlgebras.ofSimplicialAlgebraFunctor k ≫ animatedAlgebras.ι k =
        MonoidalClosed.curry (simplicialPointsMap k) := rfl
    rw [animatedValue, reassoc_of% e, SSet.evalAt, ← Category.assoc, comp_lift, comp_const,
      Category.comp_id]
    conv_rhs => rw [← MonoidalClosed.uncurry_curry (simplicialPointsMap k),
      MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  rw [h]
  ext d x
  refine congrArg ofOrderFunctor (CategoryTheory.Functor.ext (fun _ => rfl) fun a b h => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  let x' : ComposableArrows (SimplicialObject (CommAlgCat.{u} k)) d.unop.len := x
  exact (congrArg (· ≫ ((simplicialPoints k).map (x'.map ((down.{u} _).map h))).app (op ⟨1⟩))
    (((simplicialPoints k).obj (x'.obj a.down)).map_id (op ⟨1⟩))).trans (Category.id_comp _)

/-- **The affine line**: its points over an animated algebra are the elements of the algebra. -/
def affineLine : Prestack k :=
  ⟨Over.mk (classifiedFibration.proj (animatedValue k ⟨1⟩)),
    have := kanComplexNerve_isQuasicategory.{u}
    MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.rlp) _ _
      (altSlice.leftFibrations_forget _)⟩

/-- The elements of simplicial algebras, on the category with lifted morphisms. -/
abbrev liftedElements :
    ULiftHom.{u + 1} (SimplicialObject (CommAlgCat.{u} k)) ⥤ Spaces.{u} :=
  ULiftHom.down ⋙ elements k

/-- The elements of simplicial algebras, one universe up. -/
abbrev elementSpaces : ULiftHom.{u + 1} (SimplicialObject (CommAlgCat.{u} k)) ⥤ SSet.{u + 1} :=
  liftedValues (liftedElements k)

/-- The elements of simplicial algebras are points of the line. -/
def elementsMap : relativeNerve (elementSpaces k) ⟶ (affineLine k).points :=
  pullback.lift (relativeNerve.proj _ ≫ (nerveDownIso _).hom ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k) (pointsMap _) (by
      rw [pointsMap_projection, Category.assoc, Category.assoc,
        ofSimplicialAlgebraFunctor_animatedValue]
      rfl)

/-- They lie over the animated algebras. -/
theorem elementsMap_proj : elementsMap k ≫ (affineLine k).proj =
    relativeNerve.proj _ ≫ (nerveDownIso _).hom ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k :=
  pullback.lift_fst _ _ _


/-- The elements of a point of the line, in pointed spaces. -/
def affineLine.element : (affineLine k).points ⟶ altSliceUnder kanComplexNerve.point.{u} :=
  pullback.snd _ _

/-- The line is the base change of pointed spaces along the elements of animated algebras. -/
theorem affineLine.isPullback :
    IsPullback (element k) (affineLine k).proj pointedSpacesProjection (animatedValue k ⟨1⟩) :=
  (IsPullback.of_hasPullback (animatedValue k ⟨1⟩) pointedSpacesProjection).flip

/-- The element of an element is itself. -/
theorem elementsMap_element : elementsMap k ≫ affineLine.element k = pointsMap _ :=
  pullback.lift_snd _ _ _

/-- The elements of a simplicial algebra, as a vertex of spaces. -/
theorem animatedValue_vertex (B : SimplicialObject (CommAlgCat.{u} k)) :
    (animatedAlgebras.ofSimplicialAlgebraFunctor k ≫ animatedValue k ⟨1⟩).app (op ⦋0⦌)
      (ComposableArrows.mk₀ B) = vertexOf ((elements k).obj B) := by
  rw [ofSimplicialAlgebraFunctor_animatedValue]
  exact nerveToCoherent_objVertex (liftedElements k) (ULiftHom.up.obj B)

variable {k}

/-- A simplicial algebra, as a vertex of animated algebras. -/
abbrev algebraVertex (B : SimplicialObject (CommAlgCat.{u} k)) : (animatedAlgebras k) _⦋0⦌ :=
  (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B)

variable (B : SimplicialObject (CommAlgCat.{u} k))

/-- The elements of a simplicial algebra, as points of the line over it. -/
def elementsFibre : (elementSpaces k).obj (ULiftHom.up.obj B) ⟶
    pullback (affineLine k).proj (SSet.const (X := Δ[0]) (algebraVertex B)) :=
  pullback.lift (valueIncl _ _ ≫ elementsMap k) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, elementsMap_proj, ← Category.assoc, Monadicity.valueIncl_proj, const_comp,
      comp_const]
    rfl)

/-- The underlying points of the line. -/
theorem elementsFibre_fst :
    elementsFibre B ≫ pullback.fst _ _ = valueIncl _ _ ≫ elementsMap k :=
  pullback.lift_fst _ _ _

/-- **The points of the line over a simplicial algebra are weakly its elements.** -/
theorem isWeakEquivalence_elementsFibre : HigherCat.IsWeakEquivalence (elementsFibre B) := by
  have hz := (animatedValue_vertex k B).symm
  have sq := (IsPullback.of_hasPullback (affineLine k).proj
    (SSet.const (X := Δ[0]) (algebraVertex B))).paste_horiz (affineLine.isPullback k)
  rw [const_comp (algebraVertex B) (animatedValue k ⟨1⟩)] at sq
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso sq.isoPullback.hom) ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
    (isWeakEquivalence_pointsMap (liftedElements k) (ULiftHom.up.obj B) hz ?_)
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.isoPullback_hom_fst).trans ?_)
    rw [elementsFibre, pullback.lift_fst_assoc, Category.assoc, elementsMap_element]
  · rw [Category.assoc, pointsMap_projection, ← Category.assoc, Monadicity.valueIncl_proj,
      const_comp, comp_const]
    exact congrArg SSet.const ((nerveToCoherent_objVertex _ _).trans hz)

/-- An element of an algebra, as an element of the constant simplicial algebra. -/
def constantElement {K : CommAlgCat.{u} k} (x : K) :
    ((elementSpaces k).obj (ULiftHom.up.obj ((Functor.const SimplexCategoryᵒᵖ).obj K))) _⦋0⦌ :=
  ULift.up fun _ => x

/-- **An element of an algebra, as a point of the affine line over it.** -/
def linePoint {K : CommAlgCat.{u} k} (x : K) : (affineLine k).points _⦋0⦌ :=
  (valueIncl _ _ ≫ elementsMap k).app _ (constantElement x)

end FurtherNotions
