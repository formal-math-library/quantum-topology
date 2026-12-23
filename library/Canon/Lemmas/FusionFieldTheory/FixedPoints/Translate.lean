/-
Homotopy fixed points with a translated underlying point.
-/
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.UniversalSpaceFiller

/-!
# Translates of homotopy fixed points

* `FusionFieldTheory.exists_fixedPoint_forget_eq_of_smul`: a homotopy fixed point whose underlying
  point is a translate of `y` can be changed to one with underlying point `y`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable {G Y : SSet.{u}} [GrpObj G] [ModObj G Y]

/-- A homotopy fixed point whose underlying point is the translate of `y` by an element `a` gives
one with underlying point `y`, by composition with the right translation of the universal space
by the inverse of `a`. -/
theorem exists_fixedPoint_forget_eq_of_smul (a : G _⦋0⦌) (y : Y _⦋0⦌)
    (h : (homotopyFixedPoints G Y) _⦋0⦌)
    (hh : (homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h = smulApp G Y a y) :
    ∃ h' : (homotopyFixedPoints G Y) _⦋0⦌,
      (homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h' = y := by
  let v : universalSpace G ⟶ universalSpace G :=
    { app := fun c => ↾fun x i => mulApp G (x i) (G.map (c.unop.const ⦋0⦌ 0).op (invApp G a))
      naturality := fun c d θ => by
        ext x
        funext i
        refine Eq.trans ?_ (map_mulApp G θ (x (θ.unop.toOrderHom i)) _).symm
        exact congrArg (mulApp G _) (Functor.map_comp_apply G (c.unop.const ⦋0⦌ 0).op θ _) }
  have hv : IsModHom G v := (isModHom_iff_smulApp G _ _ v).2 fun c g p =>
    funext fun i => mulApp_assoc G g (p i) _
  let w : (equivariantHom G (universalSpace G) (universalSpace G)).toSSet _⦋0⦌ :=
    ⟨_, (ofNatTrans_mem_equivariantHom_iff G _ _ v _).2 hv⟩
  refine ⟨(equivariantHom.precomp w).app (op ⦋0⦌) h, ?_⟩
  have key : smulApp G Y (invApp G a) ((homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h) = y := by
    rw [hh, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]
  refine Eq.trans ?_ key
  refine (homotopyFixedPoints.forget_app_apply G Y _ _).trans ?_
  refine Eq.trans ?_ ((h.2 (op ⦋0⦌) (𝟙 _) (invApp G a) fun _ => oneApp G _).trans
    (congrArg (smulApp G Y (invApp G a))
      (homotopyFixedPoints.forget_app_apply G Y _ h).symm))
  refine congrArg (h.1.app (op ⦋0⦌) (𝟙 _)) (funext fun i => ?_)
  change mulApp G (oneApp G _)
      (G.map ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op (invApp G a)) =
    mulApp G (invApp G a) (oneApp G _)
  rw [oneApp_mulApp, mulApp_oneApp, show ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op =
    𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]

end FusionFieldTheory
