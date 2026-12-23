/-
The 2-cells of the endomorphism 2-category of a regular module.
-/
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit

/-!
# 2-cells of linear module endofunctors of the regular module

For a monoidal 2-category acting on itself the value at the unit is fully faithful on the 2-cells
of `End`.

* `HigherFusion.LinearModuleEnd.evalUnit_bijective`: the bijection.
* `HigherFusion.LinearModuleEnd.nonempty_iso_of_evalUnit`: isomorphisms lift.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory

namespace HigherFusion.LinearModuleEnd

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  {MC : MonoidalBicategory C} [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  {X Y : LinearModuleEnd k (ModuleTwoCategory.regular MC)}

/-- A 2-cell of `End` of the regular module is the same as a 2-cell between the values at the
unit. -/
theorem evalUnit_bijective (T T' : X ⟶ Y) :
    Function.Bijective fun Γ : T ⟶ T' => Γ.hom.1.as.app MC.tensorUnit.unit := by
  refine ⟨fun Γ Δ e => InducedBicategory.hom₂_ext (Subtype.ext
    ((ModuleTwoFunctor.existsUnique_isModuleModification (θ := T.hom) (φ := T'.hom) _).unique
      ⟨Γ.hom.2, e⟩ ⟨Δ.hom.2, rfl⟩)), fun h => ?_⟩
  obtain ⟨Γ, hΓ, e⟩ := (ModuleTwoFunctor.existsUnique_isModuleModification h).exists
  exact ⟨InducedBicategory.mkHom₂ ⟨Γ, hΓ⟩, e⟩

/-- Two 1-cells with isomorphic values at the unit are isomorphic. -/
theorem nonempty_iso_of_evalUnit (T T' : X ⟶ Y)
    (e : T.hom.trans.app MC.tensorUnit.unit ≅ T'.hom.trans.app MC.tensorUnit.unit) :
    Nonempty (T ≅ T') := by
  obtain ⟨Γ, hΓ⟩ := (evalUnit_bijective T T').2 e.hom
  obtain ⟨Δ, hΔ⟩ := (evalUnit_bijective T' T).2 e.inv
  exact ⟨⟨Γ, Δ, (evalUnit_bijective T T).1 ((congrArg₂ (· ≫ ·) hΓ hΔ).trans e.hom_inv_id),
    (evalUnit_bijective T' T').1 ((congrArg₂ (· ≫ ·) hΔ hΓ).trans e.inv_hom_id)⟩⟩

end HigherFusion.LinearModuleEnd
