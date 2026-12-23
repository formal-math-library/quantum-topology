/-
Modules over a Hopf algebra: dual actions, braiding maps and the ribbon category.
-/
import Canon.Bridge.Proofs.Hopf.FDRepRibbon
import Canon.Hopf.FDRep.LeftDual
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Dual
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.LeftDualModule
import Canon.Published3.Hopf.BraidingMap
import Canon.RingTheory.HopfAlgebra.IteratedDual

/-!
# Modules over a Hopf algebra: duals, braiding maps and the ribbon category

An object of `Canon.FinDimModule k A` is a finite-dimensional space with an action of the Hopf
algebra `A`.  Some proofs build its duals, the maps `x ⊗ y ↦ ∑ bᵢ y ⊗ aᵢ x` and the twist of a
ribbon element on these objects.  We compare them with the official ones.  The functor
`Hopf.FDRep.toModule k A`, an equivalence of monoidal categories, repackages a representation as a
module and changes neither spaces nor linear maps.

## Main results

* `Published3.Links.dualAction_eq_dualRep`, `Published3.Links.dualModule_eq`: the dual module is the
  dual space with the dual representation.
* `Published3.Links.iterDual_one_eq_leftDualAction`: the action through the inverse of the antipode.
* `Published3.Links.toModule_leftDual_eq_leftDualModule`: repackaging carries left duals to
  `Canon.FinDimModule.leftDualModule`.
* `Published3.Links.braidingMap_eq_braidingMap`: the maps of a two-tensor are equal.
* `Published3.Links.toModule_mapIso_twist`, `Published3.Links.toModule_ribbonCategory`: repackaging
  carries the twist of a ribbon element, and its ribbon category, to those of the modules.
-/

universe u v

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Hopf.FDRep (toModule)
open scoped TensorProduct

namespace Published3.Links

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- **Dual actions.** The action of `A` on the dual space of a module is the dual of the
representation on the module. -/
theorem dualAction_eq_dualRep (X : Canon.FinDimModule k A) :
    Canon.FinDimModule.dualAction X = Hopf.dualRep X.action :=
  rfl

/-- **Dual modules.** The dual of a module is its dual space with the dual representation. -/
theorem dualModule_eq (X : Canon.FinDimModule k A) :
    Canon.FinDimModule.dualModule X =
      ⟨FGModuleCat.of k (Module.Dual k X), Hopf.dualRep X.action⟩ :=
  rfl

/-- **Duals through the inverse of the antipode.** For a module `X` over a Hopf algebra with
bijective antipode, the official dual `X^(1∨)` is the dual space of `X` with the action
`Canon.FinDimModule.leftDualAction`.  The official dual is defined for modules of any dimension. -/
theorem iterDual_one_eq_leftDualAction
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := A))) (X : Canon.FinDimModule k A) :
    HopfAlgebra.HModule.iterDual hS (HopfAlgebra.HModule.of X X.action) 1 =
      HopfAlgebra.HModule.of (Module.Dual k X) (Canon.FinDimModule.leftDualAction hS X) :=
  rfl

/-- **Left duals.** Repackaging carries the left dual of a representation, in the rigid category of
the representations of a Hopf algebra with bijective antipode, to the left dual module. -/
theorem toModule_leftDual_eq_leftDualModule
    [hS : Fact (Function.Bijective (HopfAlgebra.antipode k (A := A)))] (M : Hopf.FDRep k A) :
    letI := (Hopf.FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
    (toModule k A).obj (ᘁM) = Canon.FinDimModule.leftDualModule hS.out ((toModule k A).obj M) :=
  rfl

/-- **Braiding maps.** For an element `∑ aᵢ ⊗ bᵢ` of `A ⊗ A`, the two linear maps
`x ⊗ y ↦ ∑ bᵢ y ⊗ aᵢ x` are equal.  The official one is defined for modules of any dimension, over
any algebra. -/
theorem braidingMap_eq_braidingMap (X Y : Canon.FinDimModule k A) :
    Canon.FinDimModule.braidingMap X Y = Published3.braidingMap X.action Y.action :=
  rfl

variable {R : A ⊗[k] A} {v : A}

/-- **The twist.** Repackaging carries the twist of a representation, for a ribbon element `v`, to
the twist of the module for `v`. -/
theorem toModule_mapIso_twist (hv : Hopf.IsRibbonElement k R v) (M : Hopf.FDRep k A) :
    (toModule k A).mapIso ((Hopf.FDRep.twist hv).app M) =
      Canon.FinDimModule.twistIso hv.toOther ((toModule k A).obj M) :=
  Iso.ext (Hopf.FDRep.preservesTwist_toModule hv M)

/-- **The ribbon category.** For a ribbon element `v`, repackaging carries the braiding and the
twist of the official ribbon category of the representations to the braiding and the twist of the
ribbon category `Canon.FinDimModule.ribbonCategory` of the modules. -/
theorem toModule_ribbonCategory (hv : Hopf.IsRibbonElement k R v) :
    letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    letI := Canon.FinDimModule.ribbonCategory hv.toOther
    (∀ M N : Hopf.FDRep k A, (toModule k A).map (β_ M N).hom =
      δ (toModule k A) M N ≫ (β_ ((toModule k A).obj M) ((toModule k A).obj N)).hom ≫
        μ (toModule k A) N M) ∧
      ∀ M : Hopf.FDRep k A, (toModule k A).map ((Hopf.FDRep.ribbonCategory hv).1.2.hom.app M) =
        (Canon.RibbonCategory.twist ((toModule k A).obj M)).hom :=
  ⟨fun _ _ => Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
      TensorProduct.ext' fun _ _ => rfl,
    Hopf.FDRep.preservesTwist_toModule hv⟩

end Published3.Links
