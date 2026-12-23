import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Mathlib.CategoryTheory.Center.Basic

/-!
# The action of functions on all sheaves of an affine prestack

On a prestack with a strongly initial dg point over `R` sheaves are modules over `R`, so the
classes of degree zero act on every sheaf, naturally.  Pullback along an edge over `φ` carries
the action of a class to that of its image, and the action is additive in the class.

## Main results

* `LanglandsTheory.scalarAction`: the action, with `LanglandsTheory.valueFunctor_map_scalarAction`.
* `LanglandsTheory.scalarAction_eq`: recognition.
* `LanglandsTheory.map_scalarAction`: pullback.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)

/-- The action of a class of degree zero on a sheaf. -/
def scalarAction (c : CommDGAlgCat.zeroHomology R.1) (M : qcohHo.obj (op Z)) : M ⟶ M :=
  have := isEquivalence_valueFunctor ha hai
  (valueFunctor ha).preimage (scalarEnd c _)

/-- The action is multiplication on values. -/
theorem valueFunctor_map_scalarAction (c : CommDGAlgCat.zeroHomology R.1) (M : qcohHo.obj (op Z)) :
    (valueFunctor ha).map (scalarAction ha hai c M) = scalarEnd c _ := by
  have := isEquivalence_valueFunctor ha hai
  exact (valueFunctor ha).map_preimage _

/-- An endomorphism that is multiplication on values is the action. -/
theorem scalarAction_eq {c : CommDGAlgCat.zeroHomology R.1} {M : qcohHo.obj (op Z)} {τ : M ⟶ M}
    (h : (valueFunctor ha).map τ = scalarEnd c _) : scalarAction ha hai c M = τ := by
  have := isEquivalence_valueFunctor ha hai
  exact (valueFunctor ha).map_injective
    ((valueFunctor_map_scalarAction ha hai c M).trans h.symm)

/-- The action is natural. -/
theorem scalarAction_naturality (c : CommDGAlgCat.zeroHomology R.1) {M N : qcohHo.obj (op Z)}
    (f : M ⟶ N) : f ≫ scalarAction ha hai c N = scalarAction ha hai c M ≫ f := by
  have := isEquivalence_valueFunctor ha hai
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  refine (valueFunctor ha).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, valueFunctor_map_scalarAction,
    valueFunctor_map_scalarAction]
  exact scalarEnd_naturality c _

variable [Preadditive (qcohHo.obj (op Z))]

/-- The action is additive in the class. -/
theorem scalarAction_sub (c d : CommDGAlgCat.zeroHomology R.1) (M : qcohHo.obj (op Z)) :
    scalarAction ha hai (c - d) M = scalarAction ha hai c M - scalarAction ha hai d M := by
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  have := additive_valueFunctor ha hai
  refine scalarAction_eq ha hai ?_
  rw [Functor.map_sub, valueFunctor_map_scalarAction, valueFunctor_map_scalarAction]
  exact (congrArg (fun z : CatCenter _ => z.app _) (map_sub (scalarCenter R) c d)).symm

/-- The zero class acts as zero. -/
theorem scalarAction_zero (M : qcohHo.obj (op Z)) : scalarAction ha hai 0 M = 0 := by
  rw [← sub_self (0 : CommDGAlgCat.zeroHomology R.1), scalarAction_sub, sub_self]

omit [Preadditive (qcohHo.obj (op Z))]
variable (hb : (dgPoints.algebra Y).app _ b = algebraVertex S) (hbi : IsStronglyInitial b)

/-- **Pullback carries the action of a class to that of its image.** -/
theorem map_scalarAction (m : Y ⟶ Z) {φ : R.1 ⟶ S.1}
    (e : SSet.Edge a ((dgPointsMap m).app _ b))
    (he : (dgPoints.algebra Z).app _ e.edge = (algebraEdge φ).edge)
    (c : CommDGAlgCat.zeroHomology R.1) (M : qcohHo.obj (op Z)) :
    (sheafPullback m).map (scalarAction ha hai c M) =
      scalarAction hb hbi (CommDGAlgCat.zeroHomologyMap φ c) ((sheafPullback m).obj M) := by
  refine (scalarAction_eq hb hbi ?_).symm
  let := hoPreadditive (isStableCategory_moduleCategory S)
  have := hasBinaryBiproducts_hoModule S
  obtain ⟨i⟩ := nonempty_valueFunctor_square m ha hb e he
  refine (cancel_mono (i.hom.app M)).1 ((i.hom.naturality _).trans ?_)
  refine Eq.trans (congrArg (i.hom.app M ≫ ·) ?_) (scalarEnd_naturality _ _)
  exact (congrArg (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map
    (valueFunctor_map_scalarAction ha hai c M)).trans (map_baseChange_scalarEnd φ c _)

end LanglandsTheory

end
