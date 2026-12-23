import Canon.Published2.GradedVect.FiberDual

/-!
# Tensor products of graded vector spaces as composites of module endofunctors

The functor `Published2.GradedVect.fiberDual` from graded vector spaces to endofunctors of the
module category of vector spaces over the representations of a group is monoidal: the tensor
product `V ⊗ W` goes to the composite of the endofunctors of `V` and of `W`, first `V`.

## Main definitions

* `Published2.GradedVect.fiberDualMonoidal k G`: this monoidal structure.
-/

namespace Published2.GradedVect

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite TensorCat
open Functor.LaxLeftLinear Functor.LeftLinear

open scoped TensorProduct

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G]

attribute [local instance] fiberAction

/-- An isomorphism of module endofunctors from a natural isomorphism that commutes with the module
structures on pure tensors. -/
private noncomputable def isoOfTmul {F F' : ModuleEnd k (FDRep k G) (FGModuleCat.{u} k)}
    (e : F.toFunctor ≅ F'.toFunctor)
    (h : ∀ (X : FDRep k G) (m : FGModuleCat.{u} k) (x : X.V) (w : F.toFunctor.obj m),
      (μₗ F'.toFunctor X m).hom.hom (x ⊗ₜ[k] (e.hom.app m).hom.hom w) =
        (e.hom.app (X ⊙ₗ m)).hom.hom ((μₗ F.toFunctor X m).hom.hom (x ⊗ₜ[k] w))) :
    mop F ≅ mop F' :=
  (mopFunctor _).mapIso <| ModuleEnd.isoMk e fun X m => by
    refine (Iso.inv_comp_eq (μₗIso F.toFunctor X m)).2 (.trans ((Iso.eq_comp_inv
      (μₗIso F'.toFunctor X m)).2 ?_) (Category.assoc _ _ _))
    exact FGModuleCat.hom_ext (TensorProduct.ext' (h X m))

/-- The isomorphism `W ⊗ (V ⊗ m) ≅ (V ⊗ W) ⊗ m`, which exchanges the vectors of `V` and of `W`. -/
private noncomputable def tensorIso (V W : UntwistedVecG k G) :
    (fiberDual k G).obj V ⊗ (fiberDual k G).obj W ≅ (fiberDual k G).obj (V ⊗ W) :=
  isoOfTmul (NatIso.ofComponents (fun m => ((LinearEquiv.curry k m W.1.ι V.1.ι).symm ≪≫ₗ
    LinearEquiv.funCongrLeft k m (Equiv.prodComm V.1.ι W.1.ι)).toFGModuleCatIso) fun _ => rfl)
    fun X m x w => funext fun p => by
      change X.ρ (V.1.deg p.1 * W.1.deg p.2) x ⊗ₜ[k] w p.2 p.1 =
        X.ρ (V.1.deg p.1) (X.ρ (W.1.deg p.2) x) ⊗ₜ[k] w p.2 p.1
      rw [map_mul]
      rfl

/-- The isomorphism `m ≅ 𝟙 ⊗ m`. -/
private noncomputable def unitIso : 𝟙_ (ModuleEnd k (FDRep k G) (FGModuleCat.{u} k))ᴹᵒᵖ ≅
    (fiberDual k G).obj (𝟙_ (UntwistedVecG k G)) :=
  isoOfTmul (NatIso.ofComponents (fun m => (LinearEquiv.funUnique PUnit k m).symm.toFGModuleCatIso)
    fun _ => rfl) fun X m x w => funext fun _ => by
      change X.ρ 1 x ⊗ₜ[k] w = x ⊗ₜ[k] w
      rw [map_one]
      rfl

private theorem hom_ext {F F' : (ModuleEnd k (FDRep k G) (FGModuleCat.{u} k))ᴹᵒᵖ} {f g : F ⟶ F'}
    (h : ∀ (m : FGModuleCat.{u} k) (v : F.unmop.toFunctor.obj m),
      ((ModuleEnd.natTrans f.unmop).app m).hom.hom v =
        ((ModuleEnd.natTrans g.unmop).app m).hom.hom v) : f = g :=
  Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => FGModuleCat.hom_ext (LinearMap.ext (h m)))

variable (k G)

/-- The functor from graded vector spaces to the dual category of `Rep(G)` with respect to the fibre
functor, with the opposite tensor product, is monoidal. The endofunctor `m ↦ (V ⊗ W) ⊗ m` of a
tensor product is isomorphic to the composite of the endofunctors of `V` and `W`, by the exchange of
the two factors in `W ⊗ (V ⊗ m)`, and the endofunctor of the unit object to the identity functor. -/
noncomputable instance fiberDualMonoidal : (fiberDual k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := unitIso
    μIso := tensorIso
    μIso_hom_natural_left := fun f V => hom_ext fun _ v => funext fun p =>
      (VecG.matAct_whiskerRight f V (fun q => v q.2 q.1) p).symm
    μIso_hom_natural_right := fun V f => hom_ext fun _ v => funext fun p =>
      (VecG.matAct_pi (VecG.mat f) v p.2 p.1).trans
        (VecG.matAct_whiskerLeft f V (fun q => v q.2 q.1) p).symm
    associativity := fun U V W => hom_ext fun m v => funext fun p =>
      (VecG.matAct_of_equiv m (Equiv.prodAssoc U.1.ι V.1.ι W.1.ι) (fun _ => 1)
        (fun q => v q.2 q.1.2 q.1.1) p).trans (one_smul k _)
    left_unitality := fun V => hom_ext fun m v => funext fun p =>
      ((VecG.matAct_of_equiv m (Equiv.punitProd V.1.ι) (fun _ => (((1 : kˣ)⁻¹ : kˣ) : k))
        (fun q => v q.2) p).trans (by rw [inv_one]; exact one_smul k _)).symm
    right_unitality := fun V => hom_ext fun m v => funext fun p =>
      ((VecG.matAct_of_equiv m (Equiv.prodPUnit V.1.ι) (fun _ => 1)
        (fun q => v q.1) p).trans (one_smul k _)).symm }

end Published2.GradedVect
