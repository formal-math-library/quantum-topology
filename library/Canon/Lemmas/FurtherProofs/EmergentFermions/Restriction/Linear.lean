/-
The marked objects of a restriction of a linear monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Monoidal

/-!
# Linear restrictions

The marked objects of a restriction of a linear monoidal bicategory form a linear monoidal
bicategory.

* `FurtherProofs.EmergentFermions.Restriction.homForget`: the 1-morphisms below.
* `FurtherProofs.EmergentFermions.Restriction.isLinear_monoidal`.
-/

universe x w v u y

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- The 2-morphisms of marked objects are those below. -/
def cellEquiv {X Y : R.Obj} (f g : X ⟶ Y) : (f ⟶ g) ≃ (Hom.hom f ⟶ Hom.hom g) where
  toFun η := Cell.val η
  invFun η := ⟨η⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 1-morphisms of marked objects as 1-morphisms below. -/
def homForget (X Y : R.Obj) : (X ⟶ Y) ⥤ (X.obj ⟶ Y.obj) where
  obj f := Hom.hom f
  map η := Cell.val η

instance (X Y : R.Obj) : (homForget X Y).Full := ⟨fun η => ⟨⟨η⟩, rfl⟩⟩

instance (X Y : R.Obj) : (homForget X Y).Faithful := ⟨fun h => Cell.ext h⟩

variable [∀ a b : M, Preadditive (a ⟶ b)]

instance (X Y : R.Obj) : Preadditive (X ⟶ Y) where
  homGroup f g := (cellEquiv f g).addCommGroup
  add_comp _ _ _ η θ ι :=
    Cell.ext (Preadditive.add_comp _ _ _ (Cell.val η) (Cell.val θ) (Cell.val ι))
  comp_add _ _ _ η θ ι :=
    Cell.ext (Preadditive.comp_add _ _ _ (Cell.val η) (Cell.val θ) (Cell.val ι))

instance (k : Type y) [Semiring k] [∀ a b : M, Linear k (a ⟶ b)] (X Y : R.Obj) :
    Linear k (X ⟶ Y) where
  homModule f g := (cellEquiv f g).module k
  smul_comp _ _ _ r η θ := Cell.ext (Linear.smul_comp _ _ _ r (Cell.val η) (Cell.val θ))
  comp_smul _ _ _ η r θ := Cell.ext (Linear.comp_smul _ _ _ (Cell.val η) r (Cell.val θ))

instance (X Y : R.Obj) : (homForget X Y).Additive := ⟨rfl⟩

instance (k : Type y) [Semiring k] [∀ a b : M, Linear k (a ⟶ b)] (X Y : R.Obj) :
    (homForget X Y).Linear k := ⟨fun _ _ => rfl⟩

variable (R) (k : Type y) [Field k] [∀ a b : M, Linear k (a ⟶ b)]

instance [LocallyLinear k M] : LocallyLinear k R.Obj where
  homFinite X Y := ⟨fun f g => by
    have := (LocallyLinear.homFinite (k := k) X.obj Y.obj).finiteDimensional_hom (Hom.hom f)
      (Hom.hom g)
    exact Module.Finite.equiv ((cellEquiv f g).linearEquiv k).symm⟩
  whiskerLeft_add f _ _ η θ := Cell.ext
    (LocallyLinear.whiskerLeft_add (k := k) (Hom.hom f) (Cell.val η) (Cell.val θ))
  whiskerLeft_smul f _ _ r η :=
    Cell.ext (LocallyLinear.whiskerLeft_smul (Hom.hom f) r (Cell.val η))
  add_whiskerRight η θ h := Cell.ext
    (LocallyLinear.add_whiskerRight (k := k) (Cell.val η) (Cell.val θ) (Hom.hom h))
  smul_whiskerRight r η h :=
    Cell.ext (LocallyLinear.smul_whiskerRight r (Cell.val η) (Hom.hom h))

/-- **The marked objects form a linear monoidal bicategory.** -/
theorem isLinear_monoidal (h : MC.IsLinear k) : R.monoidal.IsLinear k :=
  have := h.toLocallyLinear
  { toLocallyLinear := inferInstance
    map₂_add_smul_right := fun η θ θ' c =>
      Cell.ext (h.map₂_add_smul_right (Cell.val η) (Cell.val θ) (Cell.val θ') c)
    map₂_add_smul_left := fun η η' θ c =>
      Cell.ext (h.map₂_add_smul_left (Cell.val η) (Cell.val η') (Cell.val θ) c) }

end FurtherProofs.EmergentFermions.Restriction
end
