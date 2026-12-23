import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Objects
import Canon.Lemmas.TensorCat.FiniteLength

/-!
# The tensor category of objects with a sign

Let `C` be a semisimple tensor category over a field in which `2` is invertible. Then so is the
category `Action C ℤˣ` of the objects of `C` with an action of `ℤˣ`. The characters of simple
objects multiply in tensor products, and the braiding of an object with itself has the same
eigenvalues with a character as without.

## Main results

* `TensorCat.isTensor_action`: `Action C ℤˣ` is a tensor category.
* `TensorCat.scalarActionTensorIso`: the characters multiply.
* `TubaWenzl.HasEigenvalues.scalarAction`: the eigenvalues of the braiding.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat.RepParity

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C]

/-- The objects with an action of `ℤˣ` in a semisimple tensor category are a tensor category. -/
theorem isTensor_action [NeZero (2 : k)] [h : IsTensor k C] [IsSemisimple C] :
    IsTensor k (Action C ℤˣ) :=
  have := isSemisimple_action k (C := C)
  have : HasFiniteBiproducts (Action C ℤˣ) := .of_hasFiniteProducts
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  { abelian := ⟨inferInstance, rfl⟩
    finite_hom := fun W W' =>
      have := h.finite_hom W.V W'.V
      let φ : (W ⟶ W') →ₗ[k] (W.V ⟶ W'.V) := (Action.forget C ℤˣ).mapLinearMap k
      .of_injective φ (Action.forget C ℤˣ).map_injective
    hasFiniteLength := fun W => (IsSemisimple.isSemisimpleObject W).hasFiniteLength
    rigid := h.rigid.elim fun (_ : RigidCategory C) => ⟨inferInstance⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    unit_end := ⟨fun _ _ hab => h.unit_end.1 (congrArg Action.Hom.hom hab), fun f =>
      (h.unit_end.2 f.hom).imp fun _ hc => Action.Hom.ext hc⟩ }

variable {k} [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The characters multiply in tensor products. -/
def scalarActionTensorIso (χ ψ : ℤˣ →* k) (X Y : C) :
    scalarAction χ X ⊗ scalarAction ψ Y ≅ scalarAction (χ * ψ) (X ⊗ Y) :=
  (scalarActionIso ((isScalarAction_scalarAction χ X).tensor
    (isScalarAction_scalarAction ψ Y))).symm

/-- An object with a character is the product of the object and of the unit with the character. -/
def trivialTensorIso (χ : ℤˣ →* k) (X : C) :
    Action.trivial ℤˣ X ⊗ scalarAction χ (𝟙_ C) ≅ scalarAction χ X :=
  Action.mkIso (ρ_ X) fun g => by
    change (𝟙 X ⊗ₘ χ g • 𝟙 (𝟙_ C)) ≫ (ρ_ X).hom = (ρ_ X).hom ≫ (χ g • 𝟙 X)
    rw [id_tensorHom, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The unit object has the trivial character. -/
def scalarActionUnitIso (k : Type w) [Field k] [Linear k C] :
    𝟙_ (Action C ℤˣ) ≅ scalarAction (1 : ℤˣ →* k) (𝟙_ C) :=
  (scalarActionIso isScalarAction_unit).symm

end TensorCat

namespace TubaWenzl

open TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The braiding of an object with itself has the same eigenvalues when the object has a sign. -/
theorem HasEigenvalues.scalarAction {X Y Z : C} {a b c : k} (h : HasEigenvalues X Y Z a b c) :
    HasEigenvalues (scalarAction (signChar k) X) (scalarAction (1 : ℤˣ →* k) Y)
      (scalarAction (1 : ℤˣ →* k) Z) a b c := by
  have hX := (isScalarAction_scalarAction (signChar k) X).tensor
    (isScalarAction_scalarAction (signChar k) X)
  rw [signChar_mul_signChar] at hX
  have key {W : Action C ℤˣ} (hW : IsScalarAction (1 : ℤˣ →* k) W) {a : k}
      (h : Nontrivial (W.V ⟶ X ⊗ X) ∧ rSymbol k X X W.V = a • LinearMap.id) :
      Nontrivial (W ⟶ TensorCat.scalarAction (signChar k) X ⊗
        TensorCat.scalarAction (signChar k) X) ∧
      rSymbol k (TensorCat.scalarAction (signChar k) X) (TensorCat.scalarAction (signChar k) X) W =
        a • LinearMap.id := by
    have : Nontrivial (W.V ⟶ (TensorCat.scalarAction (signChar k) X ⊗
      TensorCat.scalarAction (signChar k) X).V) := h.1
    exact ⟨(homEquivOfIsScalarAction hW hX).toEquiv.nontrivial,
      LinearMap.ext fun f => Action.Hom.ext (LinearMap.congr_fun h.2 f.hom)⟩
  exact ⟨key (isScalarAction_scalarAction _ Y) h.1, key (isScalarAction_scalarAction _ Z) h.2.1,
    key isScalarAction_unit h.2.2⟩

end TubaWenzl
