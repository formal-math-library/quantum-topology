/-
The half-braiding at a tensor product of actions.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitIso
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CrossAction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairPassNatural

/-!
# Half-braidings at tensor products of actions

Let `M` be a module 2-category over `C` and let `Y` be a half-braided object among the endofunctors
of `M` over the endofunctors of `M` over `C`. The inverses of the equivalences
`Y (c ▷ m) ⟶ c ▷ Y m` are the data of a module 2-functor over `C`. That the half-braiding is
monoidal gives their associativity cells.

* `FurtherProofs.EmergentFermions.restData`: the inverse of the half-braiding at the actions.
* `FurtherProofs.EmergentFermions.crossJoin`: the half-braiding at a tensor product.
* `FurtherProofs.EmergentFermions.restCell`: the associativity cells.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The half-braiding at the action of an object is an equivalence. -/
theorem isEquivalence_crossApp (c : C) (m : M) : Bicategory.IsEquivalence (crossApp X c m) := by
  obtain ⟨e, he⟩ := X.braiding.isEquivalence ((comm k A).obj c)
  have he' : e.hom.hom.trans.app m = crossApp X c m := congrArg (fun θ => θ.hom.trans.app m) he
  exact he' ▸ ⟨e.inv.hom.trans.app m, ⟨LinearModuleEnd.cellIso k (evalModule k A) e.unit m⟩,
    ⟨LinearModuleEnd.cellIso k (evalModule k A) e.counit m⟩⟩

/-- The half-braiding at the actions, as an adjoint equivalence. -/
def crossEquivalence : Bicategory.Equivalence (A.act.comp X.obj.1.toPseudofunctor)
    (((Pseudofunctor.id C).prod X.obj.1.toPseudofunctor).comp A.act) :=
  have h : Bicategory.IsEquivalence (crossTrans X) :=
    Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun p => isEquivalence_crossApp X p.1 p.2
  Bicategory.Equivalence.mkOfAdjointifyCounit h.choose_spec.1.some h.choose_spec.2.some

/-- The endofunctor with the inverse of the half-braiding at the actions. -/
def restData : ModuleTwoFunctorData A A where
  toPseudofunctor := X.obj.1.toPseudofunctor
  χ := (crossEquivalence X).inv
  χ_isEquivalence p := ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (Reduction.modAppIso (crossEquivalence X).counit p).symm
    (Reduction.modAppIso (crossEquivalence X).unit p).symm, rfl⟩

/-- The half-braiding followed by its inverse is an identity. -/
def crossUnit (c : C) (m : M) :
    𝟙 (X.obj.1.obj (A.actObj c m)) ≅ crossApp X c m ≫ (restData X).χApp c m :=
  Reduction.modAppIso (crossEquivalence X).unit (c, m)

/-- The inverse of the half-braiding followed by the half-braiding is an identity. -/
def restUnit (c : C) (m : M) :
    𝟙 (A.actObj c (X.obj.1.obj m)) ≅ (restData X).χApp c m ≫ crossApp X c m :=
  (Reduction.modAppIso (crossEquivalence X).counit (c, m)).symm

/-- The half-braiding at a tensor product is the composite of those at the factors. -/
def crossJoin (a b : C) (m : M) :
    X.obj.1.map ((pairTrans A a b).app m) ≫ crossApp X (MC.tensorObj a b) m ≅
      (crossApp X a (A.actObj b m) ≫ (A.actBy a).map (crossApp X b m)) ≫
        (pairTrans A a b).app (X.obj.1.obj m) :=
  natSquare k (evalModule k A) X.braiding.squares (pairPass k A a b) m ≪≫
    whiskerRightIso (splitIso k (evalModule k A)
      (X.braiding.monoidality ((comm k A).obj a) ((comm k A).obj b)) m) _

/-- The composite of the half-braidings at the factors with the associativity is an equivalence. -/
theorem isEquivalence_crossJoin (a b : C) (m : M) : Bicategory.IsEquivalence
    ((crossApp X a (A.actObj b m) ≫ (A.actBy a).map (crossApp X b m)) ≫
      (pairTrans A a b).app (X.obj.1.obj m)) :=
  IsEquivalence.comp (IsEquivalence.comp (isEquivalence_crossApp X a _)
      (Bicategory.isEquivalence_map (A.actBy a) (isEquivalence_crossApp X b m)))
    ⟨A.assocApp a b _, ⟨(actCounit A a b _).symm⟩, ⟨(A.assocUnit a b _).symm⟩⟩

/-- The associativity cells of the endofunctor. -/
def restCell (a b : C) (m : M) : (restData X).AssocCell a b m :=
  inverseCell (isEquivalence_crossJoin X a b m)
    (pasteUnit (pasteUnit (crossUnit X a (A.actObj b m)) ((A.actBy a).mapUnitIso (crossUnit X b m)))
      (actCounit A a b (X.obj.1.obj m)).symm)
    (pasteUnit (X.obj.1.toPseudofunctor.mapUnitIso (actCounit A a b m).symm)
      (crossUnit X (MC.tensorObj a b) m))
    (crossJoin X a b m)

end FurtherProofs.EmergentFermions

end
