import Canon.HigherFusion.FusionTwo.Classification.Superspace

/-!
# Superspaces in the next universe

A superspace is also one in the next universe, with the same homotopy classes of maps.

## Main definitions

* `HigherFusion.Superspace.lift`: superspaces in the next universe.

## Main results

* `HigherFusion.Superspace.exists_equiv_lift`: the classes of maps are the same.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

universe u

namespace HigherFusion

/-- The elements of `ℤ/2` in the next universe, in this one. -/
def ParityCat.lower : ParityCat.{u + 1} ⥤ ParityCat.{u} where
  obj _ := SingleObj.star _
  map f := (ULift.up (@id Parity.{u + 1} f).down : Parity.{u})
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The elements of `ℤ/2` in this universe, in the next one. -/
def ParityCat.raise : ParityCat.{u} ⥤ ParityCat.{u + 1} where
  obj _ := SingleObj.star _
  map f := (ULift.up (@id Parity.{u} f).down : Parity.{u + 1})
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Superspace

/-- A superspace in the next universe. -/
noncomputable def liftObj (X : Superspace.{u}) : Superspace.{u + 1} where
  X := SSet.uliftFunctor.{u + 1, u}.obj X.X
  mod :=
    { smul :=
        { app := fun n => ↾fun x => ⟨smulApp BZTwo.X X.X (x.1 ⋙ ParityCat.lower) x.2.down⟩
          naturality := fun n m θ => by
            ext x
            exact congrArg ULift.up
              (map_smulApp BZTwo.X X.X θ (x.1 ⋙ ParityCat.lower) x.2.down).symm }
      one_smul := by
        refine NatTrans.ext (funext fun n => ?_)
        ext x
        exact congrArg ULift.up (oneApp_smulApp BZTwo.X X.X x.2.down)
      mul_smul := by
        refine NatTrans.ext (funext fun n => ?_)
        ext x
        exact congrArg ULift.up (mulApp_smulApp BZTwo.X X.X (x.1.1 ⋙ ParityCat.lower)
          (x.1.2 ⋙ ParityCat.lower) x.2.down) }

/-- Superspaces in the next universe. -/
noncomputable def lift : Superspace.{u} ⥤ Superspace.{u + 1} where
  obj := liftObj
  map {X Y} f :=
    { hom := (SSet.uliftFunctor.{u + 1, u}.map f.hom : (liftObj X).X ⟶ (liftObj Y).X)
      isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x => congrArg ULift.up
        ((isModHom_iff_smulApp BZTwo.X X.X Y.X f.hom).1 inferInstance n
          (z ⋙ ParityCat.lower) x.down) }
  map_id _ := rfl
  map_comp _ _ := rfl

section

variable {X Y : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex (lift.obj Y).X]
  {n : SimplexCategoryᵒᵖ}

/-- A map of superspaces, in the next universe. -/
noncomputable def raiseMap (a : (mapSpace X Y).obj n) :
    (mapSpace (lift.obj X) (lift.obj Y)).obj n :=
  ⟨{ app := fun c b => ↾fun p => ⟨a.1.app c b (fun i => p.1 i ⋙ ParityCat.lower, p.2.down)⟩
     naturality := fun {c d} φ b => by
       ext p
       exact congrArg (fun m => ULift.up (m (fun i => p.1 i ⋙ ParityCat.lower, p.2.down)))
         (a.1.naturality φ b) },
    fun c b z p => congrArg ULift.up
      (a.2 c b (z ⋙ ParityCat.lower) (fun i => p.1 i ⋙ ParityCat.lower, p.2.down))⟩

/-- A map of superspaces of this universe, given in the next one. -/
noncomputable def lowerMap (a : (mapSpace (lift.obj X) (lift.obj Y)).obj n) :
    (mapSpace X Y).obj n :=
  ⟨{ app := fun c b => ↾fun p => (a.1.app c b (fun i => p.1 i ⋙ ParityCat.raise, ⟨p.2⟩)).down
     naturality := fun {c d} φ b => by
       ext p
       exact congrArg (fun m => ULift.down (m (fun i => p.1 i ⋙ ParityCat.raise, ⟨p.2⟩)))
         (a.1.naturality φ b) },
    fun c b z p => congrArg ULift.down
      (a.2 c b (z ⋙ ParityCat.raise) (fun i => p.1 i ⋙ ParityCat.raise, ⟨p.2⟩))⟩

end

/-- **The homotopy classes of maps of superspaces do not depend on the universe.** -/
theorem exists_equiv_lift (Y : Superspace.{u}) [SSet.KanComplex Y.X]
    [SSet.KanComplex (lift.obj Y).X] :
    ∃ e : ∀ X : Superspace.{u},
        SSet.π₀ (mapSpace X Y) ≃ SSet.π₀ (mapSpace (lift.obj X) (lift.obj Y)),
      ∀ {X X' : Superspace.{u}} (f : X ⟶ X') (x : SSet.π₀ (mapSpace X' Y)),
        e X (SSet.mapπ₀ (mapSpacePre f Y) x) =
          SSet.mapπ₀ (mapSpacePre (lift.map f) (lift.obj Y)) (e X' x) := by
  refine ⟨fun X => {
      toFun := SSet.π₀.lift (fun a => SSet.π₀.mk (raiseMap a)) fun a b h => ?_
      invFun := SSet.π₀.lift (fun a => SSet.π₀.mk (lowerMap a)) fun a b h => ?_
      left_inv := fun x => ?_
      right_inv := fun x => ?_ }, fun f x => ?_⟩
  · exact SSet.π₀.sound { edge := raiseMap h.edge
                          src_eq := congrArg raiseMap h.src_eq
                          tgt_eq := congrArg raiseMap h.tgt_eq }
  · exact SSet.π₀.sound { edge := lowerMap h.edge
                          src_eq := congrArg lowerMap h.src_eq
                          tgt_eq := congrArg lowerMap h.tgt_eq }
  all_goals
    induction x with | mk a
    rfl

end Superspace

end HigherFusion
