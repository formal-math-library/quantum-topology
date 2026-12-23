/-
The restriction of a theory with ribbon graphs exists and is unique.
-/
import Canon.Lemmas.FurtherTheory.GraphFunctorRestriction
import Canon.Lemmas.FurtherTheory.RestrictedTheory

/-!
# The restriction of a theory with ribbon graphs

* `FurtherTheory.IsGraphFunctor.existsUnique_restriction`: a symmetric monoidal functor on decorated
  surfaces and decorated cobordisms has exactly one restriction to the surfaces without marked
  points and the cobordisms without ribbons.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR

noncomputable section

universe v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- **The restriction exists and is unique.** -/
theorem IsGraphFunctor.existsUnique_restriction (h : IsGraphFunctor obj map μ u) :
    ∃! Z : ExtendedTQFTB fun S => obj (DecoratedSurface.ofExtended S),
      IsRestriction obj map μ u Z := by
  refine existsUnique_of_exists_of_unique ?_ fun Z Z' hZ hZ' => ?_
  · obtain ⟨Z, h₁, h₂, h₃⟩ := GraphRestriction.exists_restriction h
    exact ⟨Z, isRestriction_of_representatives h (fun S S' X => ⟨_, rfl, rfl,
      CobordismGraph.figure_withoutRibbons (S := .ofExtended S) (S' := .ofExtended S') rfl rfl
        X.toBordismB, h₂ S S' X⟩) h₁ h₃⟩
  · have hm : @Z.map = @Z'.map := by
      funext S S' X
      rw [hZ.map_eq, hZ'.map_eq]
    have ht : Z.tensor = Z'.tensor := by
      funext S S'
      exact LinearEquiv.toLinearMap_injective ((hZ.tensor_eq S S').trans (hZ'.tensor_eq S S').symm)
    have hu : Z.unit = Z'.unit := LinearEquiv.symm_bijective.injective
      (LinearEquiv.toLinearMap_injective (hZ.unit_eq.trans hZ'.unit_eq.symm))
    cases Z
    cases Z'
    cases hm
    cases ht
    cases hu
    rfl

end FurtherTheory

end
