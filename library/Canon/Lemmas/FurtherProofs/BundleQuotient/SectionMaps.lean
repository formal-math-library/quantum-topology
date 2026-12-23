/-
Maps of modules on a stack and their global sections.
-/
import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst

/-!
# Maps of modules on a stack and global sections

## Main results

* `AlgebraicGeometry.StackModule.app_mem_sections`: the image of a global section.
* `AlgebraicGeometry.StackModule.nonempty_sections_equiv`: sections of isomorphic modules.
-/

universe u v w

open CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {L M : StackModule p}

/-- Maps of modules on a stack take global sections to global sections. -/
theorem app_mem_sections (φ : L ⟶ M) {σ : ∀ y, Γ(L.obj y, ⊤)} (h : σ ∈ L.sections) :
    (fun y ↦ (φ.app y).app ⊤ (σ y)) ∈ M.sections := fun a b f ↦ by
  refine (pullback_map_comp_pullbackSec _ (φ.app b) (M.map f) (U := ⊤) _).symm.trans ?_
  exact congr(($(φ.naturality f)).app ⊤ (pullbackSec (p.map f).left _ ⊤ (σ b))).trans
    (congrArg ((φ.app a).app ⊤) (h a b f))

/-- Isomorphic modules on a stack have the same global sections. -/
theorem nonempty_sections_equiv (e : L ≅ M) :
    Nonempty (L.sections ≃ₗ[Γ(B, ⊤)] M.sections) := by
  refine ⟨LinearEquiv.ofLinearMap
    { toFun σ := ⟨_, app_mem_sections e.hom σ.2⟩
      map_add' σ τ := Subtype.ext (funext fun y ↦ map_add _ _ _)
      map_smul' r σ := Subtype.ext (funext fun y ↦ Hom.app_smul _ _ _) }
    { toFun σ := ⟨_, app_mem_sections e.inv σ.2⟩
      map_add' σ τ := Subtype.ext (funext fun y ↦ map_add _ _ _)
      map_smul' r σ := Subtype.ext (funext fun y ↦ Hom.app_smul _ _ _) }
    (LinearMap.ext fun σ ↦ Subtype.ext (funext fun y ↦ ?_))
    (LinearMap.ext fun σ ↦ Subtype.ext (funext fun y ↦ ?_))⟩
  · exact congr((($(e.inv_hom_id)).app y).app ⊤ (σ.1 y))
  · exact congr((($(e.hom_inv_id)).app y).app ⊤ (σ.1 y))

end AlgebraicGeometry.StackModule
