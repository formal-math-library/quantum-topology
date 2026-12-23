/-
The module 2-category of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LambdaUnique
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.PentagonCell

/-!
# The module 2-category of equivariant objects

The action on equivariant objects is a module 2-category structure lying over the given one: all
cells are those of the given one and the equations hold because they hold there.  The left
triangle respects the squares because it is the only solution of the unit equation.

* `HigherFusion.Reduction.ModuleMerge.isCompat_lambda`: the left triangle cells are compatible.
* `HigherFusion.Reduction.ModuleMerge.equivariantModule`: the module 2-category.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The associativity equivalence, with `assocTrans` as its transformation. -/
def assocEquivalence : Bicategory.Equivalence
    ((MC.tensor.prod (Pseudofunctor.id W.mergeData.Equivariant)).comp W.act)
    ((Prod.reassoc C C W.mergeData.Equivariant).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod W.act).comp W.act)) :=
  let h : Bicategory.IsEquivalence W.assocTrans :=
    Pseudofunctor.StrongTrans.isEquivalence_of_app W.assocTrans W.isEquivalence_assocTrans_app
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := W.assocTrans) h.choose_spec.1.some
    h.choose_spec.2.some

/-- The unit equivalence, with `unitTrans` as its transformation. -/
def unitEquivalence : Bicategory.Equivalence
    ((Prod.sectR MC.tensorUnit.unit W.mergeData.Equivariant).toPseudofunctor.comp W.act)
    (Pseudofunctor.id W.mergeData.Equivariant) :=
  let h : Bicategory.IsEquivalence W.unitTrans :=
    Pseudofunctor.StrongTrans.isEquivalence_of_app W.unitTrans W.isEquivalence_unitTrans_app
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := W.unitTrans) h.choose_spec.1.some
    h.choose_spec.2.some

/-- The action, associativity and unit on equivariant objects. -/
def equivariantAction : ActionData MC W.mergeData.Equivariant :=
  ⟨W.act, W.assocEquivalence, W.unitEquivalence⟩

/-- The pentagon cells. -/
def pentagonCell (a b c : C) (x : W.mergeData.Equivariant) :
    W.equivariantAction.PentagonCell a b c x :=
  MergeData.Equivariant.isoMk
    (Pointed.isoMk (A.pentagonator a b c x.obj) (W.isCompat_pentagonator a b c x.toPointed))

/-- The middle triangle cells. -/
def muCell (c : C) (x : W.mergeData.Equivariant) : W.equivariantAction.MuCell c x :=
  MergeData.Equivariant.isoMk (Pointed.isoMk (A.mu c x.obj) (W.isCompat_mu c x.toPointed))

/-- The left triangle cells are compatible. -/
theorem isCompat_lambda (c : C) (x : W.mergeData.Equivariant) :
    Pointed.IsCompat (W.equivariantAction.actHom (MC.tensorUnit.lApp c) (𝟙 x)).1
      (W.equivariantAction.assocApp MC.tensorUnit.unit c x ≫
        W.equivariantAction.unitApp (W.equivariantAction.actObj c x)).1
      (A.lambda c x.obj).hom := by
  obtain ⟨ψ, hψ⟩ := (W.equivariantAction.bijective_prismSide W.pentagonCell W.muCell c x).2
    (W.equivariantAction.prismTarget c x)
  have h : A.toActionData.prismSide A.pentagonator A.mu c x.obj ψ.1 =
      A.toActionData.prismTarget c x.obj :=
    congrArg (fun t => t.1) hψ
  rw [← (A.toActionData.bijective_prismSide A.pentagonator A.mu c x.obj).1
    (h.trans (A.prismSide_lambda c x.obj).symm)]
  exact ψ.2

/-- The left triangle cells. -/
def lambdaCell (c : C) (x : W.mergeData.Equivariant) : W.equivariantAction.LambdaCell c x :=
  MergeData.Equivariant.isoMk (Pointed.isoMk (A.lambda c x.obj) (W.isCompat_lambda c x))

/-- Equivariant objects as a module 2-category. -/
def equivariantModule : ModuleTwoCategory MC W.mergeData.Equivariant where
  toActionData := W.equivariantAction
  pentagonator := W.pentagonCell
  pentagonator_naturality f g h x :=
    Pointed.hom₂_ext (A.pentagonator_naturality f g h x.1.hom)
  lambda := W.lambdaCell
  lambda_naturality f x := Pointed.hom₂_ext (A.lambda_naturality f x.1.hom)
  mu := W.muCell
  mu_naturality f x := Pointed.hom₂_ext (A.mu_naturality f x.1.hom)
  associahedron a b c d x := Pointed.hom₂_ext (A.associahedron a b c d x.obj)
  unitPrism₂ a c x := Pointed.hom₂_ext (A.unitPrism₂ a c x.obj)
  unitPrism₃ a b x := Pointed.hom₂_ext (A.unitPrism₃ a b x.obj)

end HigherFusion.Reduction.ModuleMerge
