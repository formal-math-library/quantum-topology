/-
Module modifications from their components.
-/
import Canon.HigherFusion.FusionTwo.ModuleBicategory

/-!
# Module modifications from their components

Cells between the components of two transformations are natural as soon as they are the components
of a modification, and a modification is a module modification as soon as its components are those
of one.

* `FurtherProofs.EmergentFermions.naturality_of_app`: naturality.
* `FurtherProofs.EmergentFermions.isModuleModification_of_app`: module modifications.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

/-- Cells are natural when they are the components of a modification. -/
theorem naturality_of_app {F G : M ⥤ᵖ N} {θ θ' : F ⟶ G} (Γ : θ ⟶ θ') {e : ∀ m, θ.app m ≅ θ'.app m}
    (h : ∀ m, (e m).hom = Γ.as.app m) {m m' : M} (x : m ⟶ m') :
    F.map x ◁ (e m').hom ≫ (θ'.naturality x).hom = (θ.naturality x).hom ≫ (e m).hom ▷ G.map x := by
  rw [h, h]
  exact Γ.as.naturality x

/-- A modification with the components of a module modification is one. -/
theorem isModuleModification_of_app {C : Type u₁} [Bicategory.{w₁, v₁} C]
    {MC : MonoidalBicategory C} {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}
    {F G : ModuleTwoFunctor A B} {θ θ' : F ⟶ G} (Γ : θ ⟶ θ') {Δ : θ.trans ⟶ θ'.trans}
    (h : ∀ m, Δ.as.app m = Γ.1.as.app m) :
    ModuleTwoFunctor.Transformation.IsModuleModification Δ := fun c m ↦ by
  rw [h, h]
  exact Γ.2 c m

end FurtherProofs.EmergentFermions
