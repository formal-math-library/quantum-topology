import Canon.HigherFusion.FusionTwo.EndAssociator
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.PentagonNatural

/-!
# Components of 2-morphisms of `End_C(M)`

An equation of 2-morphisms of `End_C(M)` holds when it holds at every object; the components of
pastings and of tensors of squares are pastings and horizontal composites of components.

## Main results

* `HigherFusion.LinearModuleEnd.cellApp_tensorNat`: the component of a tensor of squares.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.LinearModuleEnd

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The component at an object of a 2-morphism of `End_C(M)`. -/
abbrev cellApp {X Y : LinearModuleEnd k A} {f g : X ⟶ Y} (η : f ⟶ g) (m : M) :
    f.hom.trans.app m ⟶ g.hom.trans.app m := η.hom.1.as.app m

/-- The component at an object of an invertible 2-morphism of `End_C(M)`. -/
def cellIso {X Y : LinearModuleEnd k A} {f g : X ⟶ Y} (η : f ≅ g) (m : M) :
    f.hom.trans.app m ≅ g.hom.trans.app m where
  hom := cellApp k A η.hom m
  inv := cellApp k A η.inv m
  hom_inv_id := congrArg (fun θ => cellApp k A θ m) η.hom_inv_id
  inv_hom_id := congrArg (fun θ => cellApp k A θ m) η.inv_hom_id

/-- The component of a pasting is the pasting of the components. -/
theorem cellApp_pasteNat {a b c a' b' c' : LinearModuleEnd k A} {u : a ⟶ a'} {v : b ⟶ b'}
    {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w) (m : M) :
    cellApp k A (pasteNat n₁ n₂).hom m = (pasteNat (cellIso k A n₁ m) (cellIso k A n₂ m)).hom :=
  rfl

/-- The component of the tensor of two squares. -/
theorem cellApp_tensorNat {a b a' b' c d c' d' : LinearModuleEnd k A} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') (m : M) :
    (hcompComp u.hom.trans x'.hom.trans v.hom.trans y'.hom.trans).hom.as.app m ≫
        cellApp k A ((tensorAssociator k A).tensorNat σ τ).hom m =
      (hcompHom₂ σ.hom.hom.1 τ.hom.hom.1).as.app m ≫
        (hcompComp x.hom.trans u'.hom.trans y.hom.trans v'.hom.trans).hom.as.app m :=
  congrArg (fun θ => cellApp k A θ m)
    (Iso.hom_inv_id_assoc ((tensor k A).mapComp (u ×ₘ v) (x' ×ₘ y'))
      (((tensorAssociator k A).tensorHomIso σ τ).hom ≫
        ((tensor k A).mapComp (x ×ₘ y) (u' ×ₘ v')).hom))

/-- The naturality of associativity is, at each object, a unit square along the rebracketing. -/
theorem cellApp_assocNat {a b c a' b' c' : LinearModuleEnd k A} (u : a ⟶ a') (v : b ⟶ b')
    (x : c ⟶ c') (m : M) :
    IsUnitSquare (cellApp k A ((tensorAssociator k A).assocNat u v x).hom m)
      ((c.1.mapComp (b.1.map (u.hom.trans.app m)) (v.hom.trans.app (a'.1.obj m))).hom ▷
          x.hom.trans.app (b'.1.obj (a'.1.obj m)) ≫ (α_ _ _ _).hom)
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
  (isUnitSquare_assocTransNatApp u.hom.trans v.hom.trans x.hom.trans m).of_eq rfl rfl

end HigherFusion.LinearModuleEnd
