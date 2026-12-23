/-
The space of coverings with lifts is a Kan fibration over the nerve of the finite sets.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.VertexFibre
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Effective
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Ulift

/-!
# Renumbering of coverings with lifts

Coverings with lifts are renumbered along isomorphisms of strings of finite sets, and the fibres of
their space are Kan complexes. So the space is a Kan fibration over the nerve of the groupoid of
finite sets, which is a Kan complex.

## Main results

* `fibration_sheets`
* `kanComplex_numbersSpace`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion Limits
  HomotopicalAlgebra CobordismProgram.Descent
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex)

namespace FurtherProofs.MultifusionClassification

open FiniteSets

/-- Selections of points are renumbered. -/
def Selection.map {I : Type*} [Category* I] {s t : I ⥤ Numbers} (r : s ⟶ t) :
    Selection s ⥤ Selection t where
  obj x := ⟨x.base, Equiv.toFun (r.app x.base) x.point⟩
  map f := f

variable {B W : Superspace.{w}} {Br : B ⟶ W}

/-- Coverings with lifts are renumbered. -/
def CoveringSimplex.renumber {n : SimplexCategory} (x : CoveringSimplex Br n)
    {s : ComposableArrows Numbers n.len} (r : s ⟶ x.sheets) : CoveringSimplex Br n where
  sheets := s
  lift := x.lift.precomp (CategoryOfElements.map (Functor.whiskerRight r Numbers.elements))
  value := x.value.precomp (Selection.map r)
  comm _ y := x.comm (y ⋙ CategoryOfElements.map (Functor.whiskerRight r Numbers.elements))

variable (Br) in
/-- The action of isomorphisms of strings of finite sets. -/
def CoveringSimplex.renumbering : Renumbering (coveringSpace.sheets Br).hom where
  act x _ _ hx r := renumber x (r ≫ eqToHom (congrArg ULift.down hx).symm)
  app_act _ _ _ _ _ := rfl
  act_id x s hx := by
    have h : CoveringSimplex.sheets x = s := congrArg ULift.down hx
    subst h
    rfl
  act_act x s _ _ hx r r' := by
    have h : CoveringSimplex.sheets x = s := congrArg ULift.down hx
    subst h
    rfl
  map_act θ x s _ hx r hx' := by
    have h : CoveringSimplex.sheets x = s := congrArg ULift.down hx
    subst h
    rfl

variable [SSet.KanComplex B.X] [SSet.KanComplex W.X]

/-- The fibres of the space of coverings with lifts are Kan complexes. -/
theorem kanComplex_familyLifts (S : Numbers) : SSet.KanComplex (familyLifts Br S) := by
  have : Fibration (pullback.fst ((ihom (points.{w} ⟨S.last⟩)).map Br.hom)
      ((MonoidalClosed.pre (constants.{w} ⟨S.last⟩)).app W.X)) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  exact isFibrant_of_fibration (pullback.fst ((ihom (points.{w} ⟨S.last⟩)).map Br.hom)
    ((MonoidalClosed.pre (constants.{w} ⟨S.last⟩)).app W.X))

variable (Br) in
/-- Coverings with lifts are a Kan fibration over the coverings. -/
theorem fibration_sheets : Fibration (coveringSpace.sheets Br).hom := by
  refine (CoveringSimplex.renumbering Br).fibration fun b => ?_
  have := isIso_toFamilyLifts Br b
  have := kanComplex_familyLifts (Br := Br) (vertexSet b)
  exact isFibrant_of_fibration (toFamilyLifts _ (sheets_toSource Br b))

/-- The nerve of the groupoid of finite sets is a Kan complex. -/
theorem kanComplex_numbersSpace : SSet.KanComplex numbersSpace.{w}.X :=
  have := kanComplex_nerve_of_groupoid Numbers
  SSet.kanComplex_uliftFunctor (nerve Numbers)

end FurtherProofs.MultifusionClassification
