import Canon.Lemmas.InfinityCat.NerveSubcomplex

/-!
# The nerve of an isomorphism of categories

## Main results

* `InfinityCat.isIso_nerveMap_of_bijective`: the nerve of a functor that is bijective on objects and
  on morphisms is an isomorphism.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The nerve of a functor that is bijective on objects and on morphisms is an isomorphism. -/
theorem isIso_nerveMap_of_bijective {D E : Type u} [Category.{v} D] [Category.{v} E] (F : D ⥤ E)
    (hobj : Function.Bijective F.obj)
    (hmap : ∀ x y, Function.Bijective (F.map : (x ⟶ y) → _)) : IsIso (nerveMap F) := by
  have : F.Faithful := ⟨fun h => (hmap _ _).1 h⟩
  have : ∀ Δ : SimplexCategoryᵒᵖ, IsIso ((nerveMap F).app Δ) := by
    intro Δ
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    rw [isIso_iff_bijective]
    refine ⟨nerveMap_app_injective F hobj.1 _, fun y =>
      exists_app_eq_of_mem_subcomplex _ ⊤ (nerveMap_app_injective F hobj.1 _)
        (fun z _ => ?_) (fun z _ => ?_) y trivial⟩
    · obtain ⟨Z, rfl⟩ := ComposableArrows.mk₀_surjective z
      obtain ⟨x, rfl⟩ := hobj.2 Z
      exact ⟨ComposableArrows.mk₀ x, nerveMap_app_mk₀ _ _⟩
    · obtain ⟨Z, Z', f, rfl⟩ := ComposableArrows.mk₁_surjective z
      obtain ⟨x, rfl⟩ := hobj.2 Z
      obtain ⟨x', rfl⟩ := hobj.2 Z'
      obtain ⟨φ, rfl⟩ := (hmap x x').2 f
      exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩
  exact NatIso.isIso_of_isIso_app _

end InfinityCat
