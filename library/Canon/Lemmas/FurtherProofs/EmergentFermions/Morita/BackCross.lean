/-
The exchange of an endofunctor with the actions is the half-braiding.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CommutesWithAction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestObject

/-!
# The exchange with the actions is the half-braiding

Let `M` be a module 2-category over `C` and let `Y` be a half-braided object among the endofunctors
of `M` over the endofunctors of `M` over `C`. It gives an endofunctor `restObj` of `M` over `C`. The
exchange `Y (c ▷ m) ⟶ c ▷ Y m` of this endofunctor with the action of an object is the half-braiding
at this action, also on 1-morphisms and at tensor products.

* `FurtherProofs.EmergentFermions.backCross_object`,
  `FurtherProofs.EmergentFermions.backCross_action`: the isomorphism `backCross` is natural.
* `FurtherProofs.EmergentFermions.backCross_tensor`: it agrees with tensor products.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {a b c : Q}

/-- Corresponding 2-morphisms of inverses, the first of which is an identity. -/
theorem core_unitOfCells {x : a ⟶ b} {y y' : b ⟶ a} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 a ≅ x ≫ y'}
    {φ : x ⟶ x} {ψ : y ⟶ y'} (h : InverseCells η η' φ ψ) (hφ : φ = 𝟙 x) :
    η.hom ≫ x ◁ ψ = η'.hom := by
  subst hφ
  simpa [InverseCells] using h

/-- Two identities next to each other. -/
theorem core_whiskerIds {x : a ⟶ b} (y : b ⟶ c) {i : x ⟶ x} (h : i = 𝟙 x) :
    x ◁ 𝟙 y ≫ i ▷ y = 𝟙 (x ≫ y) := by
  simp [h]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The isomorphism carries the unit of the exchange to that of the half-braiding. -/
theorem inverseCells_backCross (c : C) (m : M) :
    InverseCells (backUnit (restObj X) c m) (restUnit X c m) (𝟙 _) (backCross X c m).hom :=
  inverseCells_inverseCell _ _ _ (Iso.refl _)

/-- The isomorphism is natural in the object of the module. -/
theorem backCross_object (c : C) {m m' : M} (x : m ⟶ m') :
    SquareComm (exchangeNat ((comm k A).obj c).1 (restObj X) x) (crossObject X c x)
      (backCross X c m).hom (backCross X c m').hom :=
  inverseCell_squareComm ((restObj X).1.isEquivalence_χApp c m)
    ((restObj X).1.isEquivalence_χApp c m') (crossNat_id X c x ▸ isInverseSquare_crossNat X (𝟙 c) x)
    (isInverseSquare_backSquare (restObj X) (𝟙 c) x) (SquareComm.refl _)

/-- The isomorphism is natural in the acting object. -/
theorem backCross_action {c c' : C} (f : c ⟶ c') (m : M) :
    SquareComm (actionSquare ((comm k A).map f).hom (restObj X) m) (crossAction X f m)
      (backCross X c m).hom (backCross X c' m).hom :=
  inverseCell_squareComm ((restObj X).1.isEquivalence_χApp c m)
    ((restObj X).1.isEquivalence_χApp c' m)
    (isInverseSquare_changeLegs (Q := M) (isInverseSquare_crossNat X f (𝟙 m))
      (σ := A.actHomIso (Iso.refl f) (X.obj.1.mapId m)) (τ := Iso.refl _)
      (legsComm_passNat f (restObj X) m) (legsComm_crossNat X f m))
    (isInverseSquare_actPassComparison f (restObj X) m) (SquareComm.refl _)

/-- The isomorphism at a tensor product is the composite of those at the factors. -/
theorem backCross_tensor (a b : C) (m : M) :
    SquareComm (actionSquare (pairPass k A a b).hom (restObj X) m) (crossJoin X a b m)
      (whiskerRightIso (backCross X a (A.actObj b m)) _ ≪≫
        whiskerLeftIso _ ((A.actBy a).map₂Iso (backCross X b m))).hom
      (backCross X (MC.tensorObj a b) m).hom :=
  squareComm_of_isInverseSquare (Q := M) (isEquivalence_pairEnd (restObj X) a b m)
    (isInverseSquare_pairPass (restObj X) a b m) (isInverseSquare_crossJoin X a b m) rfl _ _
    (core_unitOfCells (((inverseCells_backCross X a _).pasteSecond _).comp
      (((inverseCells_backCross X b m).map (A.actBy a)).pasteFirst _))
        (core_whiskerIds (Q := M) _ ((A.actBy a).map₂_id _)))
    (core_unitOfCells (inverseCells_backCross X (MC.tensorObj a b) m) rfl)

end FurtherProofs.EmergentFermions
