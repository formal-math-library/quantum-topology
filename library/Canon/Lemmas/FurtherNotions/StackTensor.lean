import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass
import Canon.Lemmas.FurtherNotions.ModuleAssociativity

/-!
# Tensor products of modules on a stack

The tensor product of modules on a stack is associative, and the constant structure sheaf is its
unit.

## Main definitions

* `FurtherNotions.StackTensor.tensorAssoc`: the isomorphism `(L ⊗ M) ⊗ N ≅ L ⊗ (M ⊗ N)`.
* `FurtherNotions.StackTensor.constUnit`: the constant structure sheaf is the structure sheaf.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry StackModule

namespace FurtherNotions.StackTensor

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- **The tensor product is associative.** -/
def tensorAssoc (L M N : StackModule π) : (L.tensor M).tensor N ≅ L.tensor (M.tensor N) :=
  isoMk (fun y => ModuleAssociativity.assoc (L.obj y) (M.obj y) (N.obj y)) fun {a b} f => by
    refine ModuleAssociativity.pullback_hom_ext fun U l m n => ?_
    refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
    refine (congrArg (fun z => ((L.tensor (M.tensor N)).map f).app _
      (pullbackSec (π.map f).left _ U z)) (ModuleAssociativity.assocHom_tmul l m n)).trans ?_
    refine (tensor_map_pullbackSec L (M.tensor N) f l (tmul m n)).trans ?_
    refine (congrArg (tmul _) (tensor_map_pullbackSec M N f m n)).trans ?_
    refine (ModuleAssociativity.assocHom_tmul _ _ _).symm.trans ?_
    refine (congrArg ((ModuleAssociativity.assocHom _ _ _).app _) ?_)
    exact ((tensor_map_pullbackSec (L.tensor M) N f (tmul l m) n).trans
      (congrArg (tmul · _) (tensor_map_pullbackSec L M f l m))).symm

variable (π) in
/-- The constant module with value the structure sheaf is the structure sheaf. -/
def constUnit : const π (structureModule B) ≅ unit π :=
  isoMk (fun y => @asIso _ _ _ _ (unitPullback (π.obj y).hom) (isIso_unitPullback _))
    fun {_ b} f => unitPullback_comp (π.map f).left (π.obj b).hom (Over.w (π.map f))

/-- The constant structure sheaf is a unit. -/
def tensorConst (L : StackModule π) : L.tensor (const π (structureModule B)) ≅ L :=
  tensorIsoOfIso (Iso.refl L) (constUnit π) ≪≫ tensorComm L (unit π) ≪≫ unitTensor L

end FurtherNotions.StackTensor
