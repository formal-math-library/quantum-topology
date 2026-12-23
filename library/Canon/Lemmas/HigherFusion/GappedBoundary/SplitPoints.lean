/-
Two objects that are not equivalent although their identity arrows are.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.HigherCat.DwyerKan

/-!
# Two points joined in the second direction

A triple simplicial space whose levels are the Boolean functions on the vertices in the second
direction has two inequivalent objects, and any two of its 1-morphisms are equivalent. So an
arrow can lie over one that starts and ends at an object over which nothing lies.

## Main definitions and results

* `HigherFusion.PointModels.splitPoints`: the space, and `splitGamma` the constant functor at it.
* `HigherFusion.PointModels.splitTheory b`: the framed theory constant at the point `b`.
* `HigherFusion.PointModels.eq_of_isEquivalentObj_splitPoints`,
  `HigherFusion.PointModels.isEquivalentObj_arrows_splitPoints`: the two properties.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion.PointModels

/-- Two points joined only in the second direction. -/
def splitPoints : NUpleSimplicialSpace.{0} 3 :=
  let P : SimplexCategoryᵒᵖ ⥤ Type :=
    { obj := fun a => Fin (a.unop.len + 1) → Bool
      map := fun f => ↾fun g i => g (f.unop.toOrderHom i) }
  (Pi.eval (fun _ : Fin 3 => SimplexCategory) 1).op ⋙ P ⋙ discrete

/-- The point at `b`. -/
def splitPoint (b : Bool) : splitPoints.Obj := fun _ => b

/-- Equivalent objects are equal. -/
theorem eq_of_isEquivalentObj_splitPoints {x y : splitPoints.Obj}
    (h : IsEquivalentObj splitPoints x y) : x = y := by
  obtain ⟨u, -, -⟩ := h
  obtain ⟨p, -⟩ := Quot.exists_rep u
  obtain ⟨e, w, -⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths
    (hasConstantPaths_discrete_tensor _ _)
    ((lift (splitPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (splitPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2)))
    ((lift (splitPoints.objPoint x) (splitPoints.objPoint y)).app (op (zeroIndex 2)))
    (SSet.yonedaEquiv.symm p)
  have h₀ := congrArg (fun φ => φ.app (op ⦋0⦌) pointVertex) (congrArg (· ≫ fst _ _) w)
  have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) pointVertex) (congrArg (· ≫ snd _ _) w)
  funext i
  have a₀ := congrFun h₀ i
  have a₁ := congrFun h₁ i
  fin_cases i
  exact a₀.symm.trans a₁

/-- An arrow between two 1-morphisms is determined by its ends. -/
theorem subsingleton_homSpace_arrows_splitPoints (a b : (splitPoints.curry _⦋1⦌).Obj) :
    Subsingleton (((splitPoints.curry _⦋1⦌).homSpace a b).Obj) := by
  refine ⟨fun s t => ?_⟩
  obtain ⟨e, w, hs⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths
    (hasConstantPaths_discrete_tensor _ _)
    ((lift ((splitPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((splitPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op (zeroIndex 1)))
    ((lift ((splitPoints.curry _⦋1⦌).objPoint a) ((splitPoints.curry _⦋1⦌).objPoint b)).app
        (op (zeroIndex 1))) (SSet.yonedaEquiv.symm s)
  obtain ⟨e', w', ht⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths
    (hasConstantPaths_discrete_tensor _ _)
    ((lift ((splitPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((splitPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op (zeroIndex 1)))
    ((lift ((splitPoints.curry _⦋1⦌).objPoint a) ((splitPoints.curry _⦋1⦌).objPoint b)).app
        (op (zeroIndex 1))) (SSet.yonedaEquiv.symm t)
  have h₀ := congrArg (fun φ => φ.app (op ⦋0⦌) pointVertex)
    (congrArg (· ≫ fst _ _) (w.trans w'.symm))
  have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) pointVertex)
    (congrArg (· ≫ snd _ _) (w.trans w'.symm))
  obtain rfl : e = e' := by
    funext i
    fin_cases i
    · exact congrFun h₀ 0
    · exact congrFun h₁ 0
  exact SSet.yonedaEquiv.symm.injective (hs.trans ht.symm)

/-- Any two 1-morphisms are equivalent. -/
theorem isEquivalentObj_arrows_splitPoints (p q : (splitPoints.curry _⦋1⦌).Obj) :
    IsEquivalentObj (splitPoints.curry _⦋1⦌) p q := by
  have key : ∀ a b : (splitPoints.curry _⦋1⦌).Obj,
      Nonempty ((splitPoints.curry _⦋1⦌).compSpace a b a).Obj := by
    intro a b
    obtain ⟨t, -⟩ := hoPullback.exists_fst_app_eq
      ((lift ((splitPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift ((splitPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          ((splitPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app
            (op (zeroIndex 1)))
      ((lift ((splitPoints.curry _⦋1⦌).objPoint a) (lift ((splitPoints.curry _⦋1⦌).objPoint b)
        ((splitPoints.curry _⦋1⦌).objPoint a))).app (op (zeroIndex 1)))
      (fun i : Fin 3 => if i.val = 1 then b 0 else a 0)
      (Prod.ext (funext fun i => by fin_cases i; rfl)
        (Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun i => by fin_cases i; rfl)))
    exact ⟨t⟩
  have := subsingleton_homSpace_arrows_splitPoints
  obtain ⟨t⟩ := key p q
  obtain ⟨t'⟩ := key q p
  exact ⟨Quot.mk _ (objMap (compFirst _ p q p) t), Quot.mk _ (objMap (compFirst _ q p q) t'),
    ⟨t, rfl, congrArg _ (Subsingleton.elim _ _), congrArg _ (Subsingleton.elim _ _)⟩,
    ⟨t', rfl, congrArg _ (Subsingleton.elim _ _), congrArg _ (Subsingleton.elim _ _)⟩⟩

/-- The constant functor at the two points. -/
def splitGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.const _).obj splitPoints

/-- The constant map to the point `b`. -/
def splitConst (b : Bool) (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : A ⟶ splitGamma where
  app _ :=
    { app := fun K => SSet.const (Y := splitPoints.obj K)
        (show (splitPoints.obj K) _⦋0⦌ from fun _ => b)
      naturality := fun _ _ _ => by
        ext d z
        rfl }

/-- The framed theory constant at the point `b`. -/
def splitTheory (b : Bool) : (symmMonoidalFun (PBordFrGamma 3 3) splitGamma).Obj :=
  symmMonoidalFun.ofNatTrans (splitConst b _)

/-- The constant theory at `b` has the value `b` at the point. -/
theorem evalPoint_splitTheory (b : Bool) :
    (PBordFrGamma.evalPoint 3 splitGamma).app (op ⦋0⦌) (splitTheory b) = splitPoint b :=
  (symmMonoidalFun.evalAt_ofNatTrans (splitConst b (PBordFrGamma 3 3)) (op (zeroIndex 3))
    (PBordFrGamma.point 3)).trans rfl

end HigherFusion.PointModels
