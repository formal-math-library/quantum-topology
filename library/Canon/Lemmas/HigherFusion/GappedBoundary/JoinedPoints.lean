/-
Two objects that are equivalent although their identity arrows are not.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitPoints

/-!
# Two points joined in the first direction

A triple simplicial space whose levels are the Boolean functions on the vertices in the first
direction has two equivalent objects, and equivalent 1-morphisms are equal. So an object can lie
over one although the identity arrow of the first does not lie over that of the second: the space
is not complete.

## Main definitions and results

* `HigherFusion.PointModels.joinedPoints`: the space, and `joinedGamma` the constant functor at it.
* `HigherFusion.PointModels.joinedTheory b`: the framed theory constant at the point `b`.
* `HigherFusion.PointModels.isEquivalentObj_joinedPoints`,
  `HigherFusion.PointModels.eq_of_isEquivalentObj_arrows_joinedPoints`: the two properties.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion.PointModels

/-- Two points joined only in the first direction. -/
def joinedPoints : NUpleSimplicialSpace.{0} 3 :=
  let P : SimplexCategoryᵒᵖ ⥤ Type :=
    { obj := fun a => Fin (a.unop.len + 1) → Bool
      map := fun f => ↾fun g i => g (f.unop.toOrderHom i) }
  (Pi.eval (fun _ : Fin 3 => SimplexCategory) 0).op ⋙ P ⋙ discrete

/-- The point at `b`. -/
def joinedPoint (b : Bool) : joinedPoints.Obj := fun _ => b

/-- A 1-morphism is determined by its ends. -/
theorem subsingleton_homSpace_joinedPoints (a b : joinedPoints.Obj) :
    Subsingleton ((joinedPoints.homSpace a b).Obj) := by
  refine ⟨fun s t => ?_⟩
  obtain ⟨e, w, hs⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths
    (hasConstantPaths_discrete_tensor _ _)
    ((lift (joinedPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (joinedPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2)))
    ((lift (joinedPoints.objPoint a) (joinedPoints.objPoint b)).app (op (zeroIndex 2)))
    (SSet.yonedaEquiv.symm s)
  obtain ⟨e', w', ht⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths
    (hasConstantPaths_discrete_tensor _ _)
    ((lift (joinedPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (joinedPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2)))
    ((lift (joinedPoints.objPoint a) (joinedPoints.objPoint b)).app (op (zeroIndex 2)))
    (SSet.yonedaEquiv.symm t)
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

/-- Any two objects are equivalent. -/
theorem isEquivalentObj_joinedPoints (x y : joinedPoints.Obj) :
    IsEquivalentObj joinedPoints x y := by
  have key : ∀ a b : joinedPoints.Obj, Nonempty (joinedPoints.compSpace a b a).Obj := by
    intro a b
    obtain ⟨t, -⟩ := hoPullback.exists_fst_app_eq
      ((lift (joinedPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (joinedPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (joinedPoints.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op (zeroIndex 2)))
      ((lift (joinedPoints.objPoint a) (lift (joinedPoints.objPoint b)
        (joinedPoints.objPoint a))).app (op (zeroIndex 2)))
      (fun i : Fin 3 => if i.val = 1 then b 0 else a 0)
      (Prod.ext (funext fun i => by fin_cases i; rfl)
        (Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun i => by fin_cases i; rfl)))
    exact ⟨t⟩
  have := subsingleton_homSpace_joinedPoints
  obtain ⟨t⟩ := key x y
  obtain ⟨t'⟩ := key y x
  exact ⟨Quot.mk _ (objMap (compFirst _ x y x) t), Quot.mk _ (objMap (compFirst _ y x y) t'),
    ⟨t, rfl, congrArg _ (Subsingleton.elim _ _), congrArg _ (Subsingleton.elim _ _)⟩,
    ⟨t', rfl, congrArg _ (Subsingleton.elim _ _), congrArg _ (Subsingleton.elim _ _)⟩⟩

/-- Equivalent 1-morphisms are equal. -/
theorem eq_of_isEquivalentObj_arrows_joinedPoints {p q : (joinedPoints.curry _⦋1⦌).Obj}
    (h : IsEquivalentObj (joinedPoints.curry _⦋1⦌) p q) : p = q := by
  obtain ⟨u, -, -⟩ := h
  obtain ⟨s, -⟩ := Quot.exists_rep u
  obtain ⟨e, w, -⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths
    (hasConstantPaths_discrete_tensor _ _)
    ((lift ((joinedPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((joinedPoints.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op (zeroIndex 1)))
    ((lift ((joinedPoints.curry _⦋1⦌).objPoint p) ((joinedPoints.curry _⦋1⦌).objPoint q)).app
        (op (zeroIndex 1))) (SSet.yonedaEquiv.symm s)
  have h₀ := congrArg (fun φ => φ.app (op ⦋0⦌) pointVertex) (congrArg (· ≫ fst _ _) w)
  have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) pointVertex) (congrArg (· ≫ snd _ _) w)
  funext i
  exact (congrFun h₀ i).symm.trans (congrFun h₁ i)

/-- The constant functor at the two points. -/
def joinedGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.const _).obj joinedPoints

/-- The constant map to the point `b`. -/
def joinedConst (b : Bool) (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : A ⟶ joinedGamma where
  app _ :=
    { app := fun K => SSet.const (Y := joinedPoints.obj K)
        (show (joinedPoints.obj K) _⦋0⦌ from fun _ => b)
      naturality := fun _ _ _ => by
        ext d z
        rfl }

/-- The framed theory constant at the point `b`. -/
def joinedTheory (b : Bool) : (symmMonoidalFun (PBordFrGamma 3 3) joinedGamma).Obj :=
  symmMonoidalFun.ofNatTrans (joinedConst b _)

/-- Every 1-morphism that the constant theory at `b` takes as a value is constant at `b`. -/
theorem evalAt_joinedTheory (b : Bool) (z) :
    (symmMonoidalFun.evalAt joinedGamma
        (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) z).app (op ⦋0⦌) (joinedTheory b) =
      fun _ => b :=
  (symmMonoidalFun.evalAt_ofNatTrans (joinedConst b (PBordFrGamma 3 3)) _ z).trans rfl

end HigherFusion.PointModels
