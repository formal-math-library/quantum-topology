import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.Bicategory.MapDualPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.LiftHom.Monoidal
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer

/-!
# Fusion 2-categories with larger 1-morphisms

A fusion 2-category is monoidally equivalent to the same one with its 1-morphisms in a larger
universe, which is a fusion 2-category too.

## Main definitions

* `FurtherProofs.EmergentFermions.LiftHom.upHomomorphism`: the monoidal equivalence.

## Main results

* `FurtherProofs.EmergentFermions.exists_lift`
-/

universe v' x w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

attribute [local instance] LiftHom.bicategory

variable {M : Type u} [Bicategory.{w, v} M]

namespace LiftHom

variable (M) in
/-- The homomorphism to the bicategory with larger 1-morphisms. -/
def up : M ⥤ᵖ Lifted.{v'} M where
  obj a := Lifted.objUp a
  map f := ⟨f⟩
  map₂ η := ⟨η⟩
  mapId a := iso (Iso.refl (𝟙 a))
  mapComp f g := iso (Iso.refl (f ≫ g))
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left f _ _ η := Cell.ext ((Pseudofunctor.id M).map₂_whisker_left f η)
  map₂_whisker_right η h := Cell.ext ((Pseudofunctor.id M).map₂_whisker_right η h)
  map₂_associator f g h := Cell.ext ((Pseudofunctor.id M).map₂_associator f g h)
  map₂_left_unitor f := Cell.ext ((Pseudofunctor.id M).map₂_left_unitor f)
  map₂_right_unitor f := Cell.ext ((Pseudofunctor.id M).map₂_right_unitor f)

variable (MC : MonoidalBicategory M)

/-- The cells of the homomorphism. -/
def upData : MonoidalHomomorphismData MC.tensorUnit (monoidal.{v'} MC).tensorUnit :=
  let H := SymBicatId.monoidalId MC.tensorUnit
  { toPseudofunctor := up M
    χ := Pseudofunctor.equivalenceOfApp
      (F := ((up.{v'} M).prod (up.{v'} M)).comp (monoidal.{v'} MC).tensor)
      (G := MC.tensor.comp (up.{v'} M))
      (fun X => equivalence (Bicategory.Equivalence.id (MC.tensorObj X.1 X.2)))
      (fun f => iso (H.χ.hom.naturality f))
      (fun η => Cell.ext (H.χ.hom.naturality_naturality η))
      (fun X => Cell.ext (H.χ.hom.naturality_id X))
      (fun f g => Cell.ext (H.χ.hom.naturality_comp f g))
    ι := equivalence H.ι
    ω X Y Z := iso (H.ω X Y Z)
    ω_naturality f g h := Cell.ext (H.ω_naturality f g h)
    γ X := iso (H.γ X)
    γ_naturality f := Cell.ext (H.γ_naturality f)
    δ X := iso (H.δ X)
    δ_naturality f := Cell.ext (H.δ_naturality f) }

/-- **The monoidal homomorphism to the bicategory with larger 1-morphisms.** -/
def upHomomorphism : MonoidalHomomorphism MC (monoidal.{v'} MC) :=
  MonoidalHomomorphism.ofData (upData MC)
    (fun X Y Z W => Cell.ext (SymBicatId.monoidalId_hta1 MC X Y Z W))
    (fun X Y => Cell.ext (SymBicatId.monoidalId_hta2 MC X Y))

/-- The 2-morphisms of lifted 1-morphisms are those below. -/
def cellEquiv {X Y : Lifted.{v'} M} (f g : X ⟶ Y) : (f ⟶ g) ≃ (ULift.down f ⟶ ULift.down g) where
  toFun η := Cell.val η
  invFun η := ⟨η⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [∀ a b : M, Preadditive (a ⟶ b)]

instance (X Y : Lifted.{v'} M) : Preadditive (X ⟶ Y) where
  homGroup f g := (cellEquiv f g).addCommGroup
  add_comp _ _ _ η θ ι :=
    Cell.ext (Preadditive.add_comp _ _ _ (Cell.val η) (Cell.val θ) (Cell.val ι))
  comp_add _ _ _ η θ ι :=
    Cell.ext (Preadditive.comp_add _ _ _ (Cell.val η) (Cell.val θ) (Cell.val ι))

instance (k : Type x) [Semiring k] [∀ a b : M, Linear k (a ⟶ b)] (X Y : Lifted.{v'} M) :
    Linear k (X ⟶ Y) where
  homModule f g := (cellEquiv f g).module k
  smul_comp _ _ _ r η θ := Cell.ext (Linear.smul_comp _ _ _ r (Cell.val η) (Cell.val θ))
  comp_smul _ _ _ η r θ := Cell.ext (Linear.comp_smul _ _ _ (Cell.val η) r (Cell.val θ))

variable (k : Type x) [Field k] [∀ a b : M, Linear k (a ⟶ b)]

instance [LocallyLinear k M] : LocallyLinear k (Lifted.{v'} M) where
  homFinite X Y := ⟨fun f g => by
    have := (LocallyLinear.homFinite (k := k) X.objDown Y.objDown).finiteDimensional_hom
      (ULift.down f) (ULift.down g)
    exact Module.Finite.equiv ((cellEquiv f g).linearEquiv k).symm⟩
  whiskerLeft_add f _ _ η θ := Cell.ext
    (LocallyLinear.whiskerLeft_add (k := k) (ULift.down f) (Cell.val η) (Cell.val θ))
  whiskerLeft_smul f _ _ r η :=
    Cell.ext (LocallyLinear.whiskerLeft_smul (ULift.down f) r (Cell.val η))
  add_whiskerRight η θ h := Cell.ext
    (LocallyLinear.add_whiskerRight (k := k) (Cell.val η) (Cell.val θ) (ULift.down h))
  smul_whiskerRight r η h :=
    Cell.ext (LocallyLinear.smul_whiskerRight r (Cell.val η) (ULift.down h))

variable {k} {MC : MonoidalBicategory M}

theorem isLinear_monoidal (h : MC.IsLinear k) : (monoidal.{v'} MC).IsLinear k :=
  have := h.toLocallyLinear
  { toLocallyLinear := inferInstance
    map₂_add_smul_right := fun η θ θ' c =>
      Cell.ext (h.map₂_add_smul_right (Cell.val η) (Cell.val θ) (Cell.val θ') c)
    map₂_add_smul_left := fun η η' θ c =>
      Cell.ext (h.map₂_add_smul_left (Cell.val η) (Cell.val η') (Cell.val θ) c) }

variable (M) in
/-- The homomorphism from the bicategory with larger 1-morphisms. -/
def down : Lifted.{v'} M ⥤ᵖ M where
  obj a := a.objDown
  map f := f.down
  map₂ η := η.val
  mapId a := Iso.refl (𝟙 a.objDown)
  mapComp f g := Iso.refl (f.down ≫ g.down)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left f _ _ η := (Pseudofunctor.id M).map₂_whisker_left f.down η.val
  map₂_whisker_right η h := (Pseudofunctor.id M).map₂_whisker_right η.val h.down
  map₂_associator f g h := (Pseudofunctor.id M).map₂_associator f.down g.down h.down
  map₂_left_unitor f := (Pseudofunctor.id M).map₂_left_unitor f.down
  map₂_right_unitor f := (Pseudofunctor.id M).map₂_right_unitor f.down

instance isEquivalence_down (a b : Lifted.{v'} M) : ((down M).mapFunctor a b).IsEquivalence where
  faithful := ⟨fun h => Cell.ext h⟩
  full := ⟨fun η => ⟨⟨η⟩, rfl⟩⟩
  essSurj := ⟨fun f => ⟨⟨f⟩, ⟨Iso.refl f⟩⟩⟩

instance isEquivalence_up (a b : M) : ((up.{v'} M).mapFunctor a b).IsEquivalence where
  faithful := ⟨fun h => congrArg Cell.val h⟩
  full := ⟨fun η => ⟨Cell.val η, rfl⟩⟩
  essSurj := ⟨fun f => ⟨ULift.down f, ⟨Iso.refl f⟩⟩⟩

instance (a b : Lifted.{v'} M) : ((down M).mapFunctor a b).Additive := ⟨rfl⟩

instance (a b : Lifted.{v'} M) : ((down M).mapFunctor a b).Linear k := ⟨fun _ _ => rfl⟩

end LiftHom

open LiftHom in
/-- **Every fusion 2-category is monoidally equivalent to one with 1-morphisms in a larger
universe.** -/
theorem exists_lift {k : Type x} [Field k] {MC : MonoidalBicategory M}
    [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
    (hC : IsFusionTwoCategory k MC) :
    ∃ (D : Type u) (_ : Bicategory.{w, max v v'} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear k (a ⟶ b)) (MD : MonoidalBicategory D),
      IsFusionTwoCategory k MD ∧ AreMonoidallyEquivalent k MC MD := by
  have := hC.isLinear.toLocallyLinear
  refine ⟨Lifted.{v'} M, inferInstance, inferInstance, inferInstance, monoidal MC,
    { isLinear := isLinear_monoidal hC.isLinear
      isFiniteSemisimpleTwoCategory := ?_
      exists_rightDual := fun A => ?_
      exists_leftDual := fun A => ?_
      simple_unit := ?_ }, upHomomorphism MC,
    { isLinear := ?_, isEquivalence := ?_ }⟩
  · intro _
    exact ShortProofs.HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence (down M)
      isEquivalence_down (fun c => ⟨Lifted.objUp c, ⟨Bicategory.Equivalence.id c⟩⟩)
      hC.isFiniteSemisimpleTwoCategory
  · obtain ⟨P, rfl⟩ := hC.exists_rightDual A.objDown
    exact ⟨(upHomomorphism MC).mapDualPair P, rfl⟩
  · obtain ⟨P, rfl⟩ := hC.exists_leftDual A.objDown
    exact ⟨(upHomomorphism MC).mapDualPair P, rfl⟩
  · have := hC.simple_unit
    exact simple_obj ((up.{v'} M).mapFunctor _ _) (𝟙 MC.tensorUnit.unit)
  · exact ⟨fun _ _ => ⟨rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩
  · exact ShortProofs.HigherFusion.isEquivalence (up.{v'} M) isEquivalence_up
      fun c => ⟨c.objDown, ⟨Bicategory.Equivalence.id c⟩⟩

end FurtherProofs.EmergentFermions

end
