/-
Homotopy fixed points along a homomorphism of simplicial groups.
-/
import Canon.Lemmas.CobordismGeneral.Semilinear
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison

/-!
# Homotopy fixed points along a homomorphism

A homomorphism `φ : H ⟶ G` of simplicial groups maps the universal space of `H` to that of `G`.
So a map `f : Y ⟶ Y'` which carries the translate of a simplex of `Y` by the image of a simplex
of `H` to the translate by that simplex sends homotopy fixed points of `G` on `Y` to those of `H`
on `Y'`.

## Main definitions

* `FusionFieldTheory.fixedPointsAlong φ f hf`: this map of homotopy fixed points.

## Main results

* `FusionFieldTheory.fixedPointsAlong_forget`: it commutes with the underlying points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable {H G : SSet.{u}} [GrpObj H] [GrpObj G] (φ : H ⟶ G) [IsMonHom φ]

omit [GrpObj H] [GrpObj G] [IsMonHom φ] in
/-- The map of universal spaces given by a map of simplicial groups. -/
def universalSpaceMap : universalSpace H ⟶ universalSpace G where
  app c := ↾fun e i => φ.app c (e i)
  naturality c d θ := by
    ext e
    funext i
    exact NatTrans.naturality_apply φ θ _

/-- The map of universal spaces is semilinear. -/
theorem isSemilinear_universalSpaceMap :
    CobordismGeneral.IsSemilinear φ (universalSpaceMap φ) := fun c h e => funext fun i =>
  congrArg (fun t : H ⊗ H ⟶ G => t.app c (h, e i)) (IsMonHom.mul_hom φ)

variable {Y Y' : SSet.{u}} [ModObj G Y] [ModObj H Y'] (f : Y ⟶ Y')
  (hf : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (y : Y.obj c),
    f.app c (smulApp G Y (φ.app c h) y) = smulApp H Y' h (f.app c y))

include hf in
/-- A map equivariant along `φ` is equivariant for the action through `φ`. -/
theorem isModHom_of_alongHom :
    letI := Mod.scalarRestriction φ Y
    IsModHom H f := by
  let _ := Mod.scalarRestriction φ Y
  exact (isModHom_iff_smulApp H _ _ _).2 hf

/-- **Homotopy fixed points along a homomorphism**: restriction to the universal space of `H`,
followed by `f`. -/
def fixedPointsAlong : homotopyFixedPoints G Y ⟶ homotopyFixedPoints H Y' :=
  letI := Mod.scalarRestriction φ Y
  haveI := isModHom_of_alongHom φ f hf
  CobordismGeneral.restrictAlong (universalSpaceMap φ) (isSemilinear_universalSpaceMap φ)
      (fun _ _ _ => rfl) ≫ mapFixedPoints f

/-- The values of the image of a homotopy fixed point. -/
theorem fixedPointsAlong_app_val_app {n c : SimplexCategoryᵒᵖ}
    (a : (homotopyFixedPoints G Y).obj n) (b : n ⟶ c) (e : (universalSpace H).obj c) :
    ((fixedPointsAlong φ f hf).app n a).1.app c b e =
      f.app c (a.1.app c b ((universalSpaceMap φ).app c e)) :=
  rfl

/-- The underlying point of the image is the image of the underlying point. -/
theorem fixedPointsAlong_forget :
    fixedPointsAlong φ f hf ≫ homotopyFixedPoints.forget H Y' =
      homotopyFixedPoints.forget G Y ≫ f := by
  ext n a
  change (homotopyFixedPoints.forget H Y').app n ((fixedPointsAlong φ f hf).app n a) =
    f.app n ((homotopyFixedPoints.forget G Y).app n a)
  rw [homotopyFixedPoints.forget_app_apply, homotopyFixedPoints.forget_app_apply]
  refine (fixedPointsAlong_app_val_app φ f hf a (𝟙 n) fun _ => oneApp H n).trans
    (congrArg (fun x => f.app n (a.1.app n (𝟙 n) x)) (funext fun i => ?_))
  exact congrArg (fun t : 𝟙_ SSet.{u} ⟶ G => t.app n PUnit.unit) (IsMonHom.one_hom φ)

end FusionFieldTheory
