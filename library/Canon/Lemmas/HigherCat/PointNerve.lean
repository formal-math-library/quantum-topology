import Canon.Lemmas.HigherCat.NerveEquivalence

/-!
# Nerves that are points

The nerve of a category with one object and one arrow has one simplex in every dimension.

## Main results

* `HigherCat.isIso_toUnit_nerve`
-/

universe u

open CategoryTheory CartesianMonoidalCategory

namespace HigherCat

/-- The nerve of a category with one object and one arrow is a point. -/
theorem isIso_toUnit_nerve (C : Type u) [Category.{u} C] [Nonempty C] (h₀ : ∀ x y : C, x = y)
    (h₁ : ∀ x y : C, Subsingleton (x ⟶ y)) : IsIso (toUnit (nerve C)) := by
  have : ∀ d, IsIso ((toUnit (nerve C)).app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun a b _ => CategoryTheory.Functor.ext (fun _ => h₀ _ _) fun _ _ _ => (h₁ _ _).elim _ _,
      fun b => ⟨(Functor.const _).obj (Classical.arbitrary C), rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

end HigherCat
