import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CompactObjects.HomotopyCocone
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction

/-!
# Components of colimits of spaces

A component of a colimit of spaces comes from a value of the diagram, for every indexing
simplicial set.

## Main results

* `InfinityCat.IsColimitCocone.exists_leg_eq`: the elements of a colimit of types.
* `InfinityCat.IsColimitCocone.exists_stage_component`: the components of a colimit of spaces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K : SSet.{u + 1}}

/-- The elements of a colimit of types come from the values of the diagram. -/
theorem IsColimitCocone.exists_leg_eq {h : K ⊗ Δ[1] ⟶ (nerve (Type u) : SSet.{u + 1})}
    {x : (nerve (Type u) : SSet.{u + 1}) _⦋0⦌} (hh : IsColimitCocone h x) (c : nerveEquiv x) :
    ∃ (v : K _⦋0⦌) (d : nerveEquiv ((ι₀ ≫ h).app _ v)),
      nerve.homEquiv (cylinderLeg h hh.1 v) d = c := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  let α : ∀ k : K _⦋0⦌, nerveEquiv ((ι₀ ≫ h).app _ k) ⟶ X := fun k =>
    nerve.homEquiv (cylinderLeg h hh.1 k)
  have hα : ∀ k, h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
      (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α k) := fun k =>
    (component_eq_app_σ h k).symm.trans
      ((ComposableArrows.mk₁_hom _).symm.trans
        (nerve.mk₁_homEquiv_apply (cylinderLeg h hh.1 k)).symm)
  have key := (isColimitCocone_nerve_iff_of_legs.{u, u + 1} h rfl hh.1 hα).1 hh
  let P : X → Prop := fun a => ∃ (v : K _⦋0⦌) (d : nerveEquiv ((ι₀ ≫ h).app _ v)), α v d = a
  have hP : (↾fun a => ULift.up (P a) : X ⟶ ULift.{u} Prop) = ↾fun _ => ULift.up True :=
    (key (ULift.{u} Prop) (fun _ => ↾fun _ => ULift.up True) fun _ => rfl).unique
      (fun k => by
        refine ConcreteCategory.hom_ext _ _ fun d => ?_
        exact congrArg ULift.up (eq_true ⟨k, d, rfl⟩)) fun k => rfl
  exact of_eq_true (congrArg ULift.down (ConcreteCategory.congr_hom hP c))

/-- **A component of a colimit of spaces comes from a value of the diagram.** -/
theorem IsColimitCocone.exists_stage_component
    {h : K ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (hh : IsColimitCocone h x)
    (c : nerveEquiv (componentsMap.app _ x)) :
    ∃ (v : K _⦋0⦌) (d : nerveEquiv (componentsMap.app _ ((ι₀ ≫ h).app _ v))),
      nerve.homEquiv ((cylinderLeg h hh.1 v).map componentsMap) d = c :=
  (componentsAdjunction.isColimitCocone_comp hh).exists_leg_eq c

end InfinityCat

end
