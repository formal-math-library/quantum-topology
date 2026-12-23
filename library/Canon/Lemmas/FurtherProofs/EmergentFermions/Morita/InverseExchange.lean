/-
The exchange of the action of an object inverts that of the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassMap

/-!
# The exchange with the action of an object

Let `M` be a module 2-category over `C`. The endofunctors of `M` exchange with the action of an
object of `C`, and the action exchanges with the endofunctors. These two exchanges are inverse to
each other on 1-morphisms.

* `FurtherProofs.EmergentFermions.backSquare`: the inverse exchange at 1-morphisms.
* `FurtherProofs.EmergentFermions.isInverseSquare_backSquare`: it is inverse.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b p q : Q}

/-- A square next to identities. -/
theorem core_passNat_id {u₀ u : a ⟶ b} {i : b ⟶ b} {x' : b ⟶ q} {x : a ⟶ p} {v : p ⟶ q}
    (e : i ≅ 𝟙 b) (s : u₀ ≅ u ≫ i) (t : u₀ ≅ u) (h : s.hom ≫ u ◁ e.hom ≫ (ρ_ u).hom = t.hom)
    (n : u ≫ x' ≅ x ≫ v) :
    LegsComm (whiskerRightIso s x' ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso u (ρ_ x' ≪≫ (λ_ x').symm ≪≫ whiskerRightIso e.symm x').symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso n (𝟙 q) ≪≫ α_ _ _ _) n t.hom (ρ_ v).hom := by
  simp only [LegsComm, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, ← h]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (F : LinearModuleEnd k A) {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m')

/-- The exchange with the action next to an identity of the endofunctor. -/
theorem legsComm_passActNat_id :
    LegsComm (passActNat (𝟙 F) f x) (F.1.χNat f x) (A.actHomIso (Iso.refl f) (ρ_ (F.1.map x))).hom
      (ρ_ (F.1.map (A.actHom f x))).hom := by
  refine core_passNat_id (Q := M) (A.actIdIso c' (F.1.obj m')) _ _ ?_ (F.1.χNat f x)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (A.act.map₂_right_unitor (f ×ₘ F.1.map x)).symm).trans ((A.act.map₂_comp _ _).symm.trans
      (congrArg A.act.map₂ (Prod.ext ?_ ?_))))
  · exact (ρ_ f).inv_hom_id
  · exact Category.id_comp _

/-- The inverse of the exchange with the action, at 1-morphisms. -/
def backSquare : F.1.map (A.actHom f x) ≫ backApp F c' m' ≅
    backApp F c m ≫ A.actHom f (F.1.map x) :=
  whiskerRightIso (ρ_ (F.1.map (A.actHom f x))).symm _ ≪≫ backNat (𝟙 F) f x ≪≫
    whiskerLeftIso _ (A.actHomIso (Iso.refl f) (ρ_ (F.1.map x)))

/-- It inverts the naturality of the exchange. -/
theorem isInverseSquare_backSquare :
    IsInverseSquare (backUnit F c m) (backUnit F c' m') (F.1.χNat f x) (backSquare F f x) :=
  isInverseSquare_changeLegs (Q := M) (isInverseSquare_backNat (𝟙 F) f x)
    (σ := A.actHomIso (Iso.refl f) (ρ_ (F.1.map x))) (τ := ρ_ (F.1.map (A.actHom f x)))
    (legsComm_passActNat_id F f x) (OppEnd.core_legsConj (Q := M) _ _ _)

end FurtherProofs.EmergentFermions

end
