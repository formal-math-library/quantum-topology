/-
Half-braided endofunctors as module 2-functors over the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ComparisonAssociativity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeCoherence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitCells

/-!
# The module 2-functor of a half-braided endofunctor

A half-braided endofunctor of a module 2-category is a module 2-functor over the evaluation action
of the endofunctors. Its exchange with an endofunctor is its half-braiding.

* `FurtherProofs.EmergentFermions.sharpFunctor`: the module 2-functor.
* `FurtherProofs.EmergentFermions.exchangeNat_sharpFunctor`,
  `FurtherProofs.EmergentFermions.exchangeSquare_sharpFunctor`,
  `FurtherProofs.EmergentFermions.exchangeSplit_sharpFunctor`: its exchange.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell overCell_naturality_id)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Category.{v₂} Q]

/-- A cell with padding that is removed again. -/
theorem core_unpad {a b c d e f : Q} (p : a ≅ b) (q : b ≅ c) (s : c ≅ d) (l : e ≅ f) (r : f ≅ d) :
    ((p ≪≫ q).symm ≪≫ (p ≪≫ q ≪≫ s ≪≫ (l ≪≫ r).symm) ≪≫ l) ≪≫ r = s := by
  ext
  simp

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}

/-- Dropping an identity. -/
theorem core_dropUnit_refl {a : D} {d : E} (ψ : F.obj a ⟶ d) :
    (dropUnit (F := F) (Iso.refl (𝟙 a)) ψ).inv ≫ (F.mapId a).hom ▷ ψ ≫ (λ_ ψ).hom = 𝟙 ψ := by
  rw [Iso.inv_comp_eq, Category.comp_id]
  exact congrArg (fun η ↦ η ▷ ψ ≫ (λ_ ψ).hom)
    (((congrArg (· ≫ _) (F.map₂_id (𝟙 a))).trans (Category.id_comp _)).symm)

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X : HalfBraided (LinearModuleEnd.monoidal k A)) {G G' : LinearModuleEnd k A}

/-- **A half-braided endofunctor is a module 2-functor over the endofunctors.** -/
def sharpFunctor : ModuleTwoFunctor (evalModule k A) (evalModule k A) :=
  functorOfAssoc (sharpData X) (sharpAssoc X) (sharpAssoc_naturality X) (sharpAssoc_axiom X)

/-- A half-braided endofunctor as an endofunctor over the endofunctors. -/
def sharpObj : LinearModuleEnd k (evalModule k A) := ⟨sharpFunctor X, X.obj.2⟩

/-- The exchange of a half-braided endofunctor is its half-braiding. -/
theorem exchangeNat_sharpFunctor (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    exchangeNat (sharpFunctor X) G x = (X.braiding.app G).hom.trans.naturality x := by
  have h : X.obj.1.toPseudofunctor.OverCell (sharpNat X (𝟙 G) x)
      ((X.braiding.app G).hom.trans.naturality x) (ρ_ _).hom (ρ_ _).hom := by
    rw [sharpNat, sharpSquare_id]
    exact OverCell.rightUnitor_hom (F := X.obj.1.toPseudofunctor) _
  exact eq_of_overCell (F := X.obj.1.toPseudofunctor)
    (((OverCell.inv (overCell_exchangeNat (sharpFunctor X) G x)).comp h).of_eq (Iso.inv_hom_id _)
      (congrArg X.obj.1.map₂ (Iso.inv_hom_id _)))

/-- The exchange of a half-braided endofunctor has the naturality squares of its half-braiding. -/
theorem exchangeSquare_sharpFunctor (θ : G ⟶ G') (m : M) :
    exchangeSquare (sharpFunctor X) θ m = sharpSquare X θ m := by
  have h := ((overCell_naturality_id (F := X.obj.1.toPseudofunctor) (X.braiding.app G).hom.trans
    m).whiskerRight (sharpSquare X θ m)).comp (OverCell.leftUnitor_hom (sharpSquare X θ m))
  exact eq_of_overCell (F := X.obj.1.toPseudofunctor)
    (((OverCell.inv (overCell_exchangeSquare (sharpFunctor X) θ m)).comp h).of_eq (Iso.inv_hom_id _)
      (congrArg X.obj.1.map₂ (core_dropUnit_refl (F := G.1.toPseudofunctor) _)))

/-- The exchange of a half-braided endofunctor with a composite splits as its half-braiding. -/
theorem exchangeSplit_sharpFunctor (G H : LinearModuleEnd k A) (m : M) :
    exchangeSplit (sharpFunctor X) G H m = sharpSplit X H G m := by
  exact core_unpad _ _ _ _ _

end FurtherProofs.EmergentFermions

end
