/-
The action of an object exchanges with the 1-morphisms of endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassMap

/-!
# The exchange of an action with a transformation of endofunctors

The action of an object `c` on a module 2-category is a module 2-functor over the endofunctors.
Its exchange with a module transformation `θ` of endofunctors is inverse to the comparison of `θ`
at `c`.

* `FurtherProofs.EmergentFermions.isInverseSquare_exchangeSquare`: this statement.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A square after an identity square. -/
theorem legsComm_afterUnitSquare {a b a' b' : Q} {x : a ⟶ a'} {y : b ⟶ b'} {u : a ⟶ b}
    {v : a' ⟶ b'} (n : u ≫ y ≅ x ≫ v) :
    LegsComm (sqVPaste (unitSquare x) n) n (λ_ u).hom (λ_ v).hom := by
  simp only [LegsComm, sqVPaste, unitSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Dropping the value at an identity. -/
theorem dropUnit_refl_hom {D : Type u₁} [Bicategory.{w₁, v₁} D] (F : D ⥤ᵖ Q) {a : D} {d : Q}
    (ψ : F.obj a ⟶ d) : (dropUnit (F := F) (Iso.refl (𝟙 a)) ψ).hom =
      (F.mapId a).hom ▷ ψ ≫ (λ_ ψ).hom := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom,
    PrelaxFunctor.map₂_id, Category.id_comp]

/-- Dropping an identity next to an identity. -/
theorem core_dropFirst (a : Q) : (ρ_ (𝟙 a)).inv ≫ (𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a)) ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom =
    𝟙 (𝟙 a) := by
  simp [unitors_equal]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}

/-- The splitting of a composite whose first factor maps to an identity. -/
theorem actSplit_dropUnit (c : C) {m m' : M} {y : m ⟶ m} (μ : y ⟶ 𝟙 m) (z : m ⟶ m') :
    (actSplit A (𝟙 c) y z).hom ≫ (A.act.map₂ (𝟙 (𝟙 c) ×ₘ μ) ≫ (A.actIdIso c m).hom) ▷ _ ≫
      (λ_ (A.actHom (𝟙 c) z)).hom = A.act.map₂ (𝟙 (𝟙 c) ×ₘ (μ ▷ z ≫ (λ_ z).hom)) :=
  overCell_unique_id (F := A.act) (X := (c, m)) (Y := (c, m'))
    ((overCell_actSplit A (𝟙 c) y z).comp
      ((Pseudofunctor.OverCell.whiskerRight ((A.act.overCell_map₂ (X := (c, m)) (Y := (c, m))
        (𝟙 (𝟙 c) ×ₘ μ)).comp (A.act.overCell_mapId (c, m))) _).comp
          (Pseudofunctor.OverCell.leftUnitor_hom (F := A.act) (idNat (A.actHom (𝟙 c) z)))))
    (A.act.overCell_map₂ (X := (c, m)) (Y := (c, m')) (𝟙 (𝟙 c) ×ₘ (μ ▷ z ≫ (λ_ z).hom)))
    (Prod.ext (core_dropFirst c) (by simp))

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- The exchange of the action of an object with a module transformation is inverse to the
comparison of the transformation. -/
theorem isInverseSquare_exchangeSquare {G G' : LinearModuleEnd k A} (θ : G ⟶ G') (c : C) (m : M) :
    IsInverseSquare (backUnit G c m) (backUnit G' c m) (θ.hom.comparison c m).symm
      (exchangeSquare (actPassFunctor k A c) θ m) := by
  have h₁ : LegsComm (G.1.χNat (𝟙 c) (𝟙 m)) (unitSquare (G.1.χApp c m))
      (A.act.map₂ (𝟙 (𝟙 c) ×ₘ (G.1.mapId m).hom) ≫ (A.actIdIso c (G.1.obj m)).hom)
      (G.1.map₂ (A.actIdIso c m).hom ≫ (G.1.mapId (A.actObj c m)).hom) :=
    (ModuleTwoFunctor.χNat_id G.1 c m).symm
  have h := (legsComm_passActNat θ (𝟙 c) (𝟙 m)).comp ((legsComm_sqVPaste_left h₁ _).comp
    (legsComm_afterUnitSquare _))
  refine isInverseSquare_changeLegs (Q := M) (isInverseSquare_backNat θ (𝟙 c) (𝟙 m))
    (σ := (A.actBy c).map₂Iso
      (dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) (θ.hom.trans.app m)))
    (τ := dropUnit (F := G.1.toPseudofunctor) ((A.actBy c).mapId m)
      (θ.hom.trans.app (A.actObj c m)))
    (h.of_eq ?_ ?_) (overCell_exchangeSquare (actPassFunctor k A c) θ m)
  · refine (actSplit_dropUnit c (G.1.mapId m).hom (θ.hom.trans.app m)).trans ?_
    exact congrArg (A.actBy c).map₂
      (dropUnit_refl_hom G.1.toPseudofunctor (θ.hom.trans.app m)).symm
  · refine (Category.id_comp _).trans ?_
    exact congrArg (fun t => (G.1.map₂ t ≫ _) ▷ _ ≫ _) (actBy_mapId A c m).symm

end FurtherProofs.EmergentFermions

end
