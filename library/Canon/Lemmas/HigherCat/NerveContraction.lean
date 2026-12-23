import Canon.Lemmas.HigherCat.NerveEquivalence

/-!
# Categories with a contraction

A category whose identity functor is joined to a constant functor by two natural transformations has
a weakly contractible nerve.  So has a category with an initial object.

## Main results

* `HigherCat.isWeakEquivalence_nerve_of_contraction`
* `HigherCat.isWeakEquivalence_nerve_of_isInitial`
-/

universe u

open CategoryTheory

namespace HigherCat

variable {C : Type u} [SmallCategory C]

/-- A category has a weakly contractible nerve if some endofunctor maps to the identity and to a
constant functor. -/
theorem isWeakEquivalence_nerve_of_contraction {T : C ⥤ C} {c : C} (α : T ⟶ 𝟭 C)
    (β : T ⟶ (Functor.const C).obj c) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve C)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.const (nerveEquiv.symm c)) ?_
    (congrArg _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine Eq.trans ?_ ((homotopyClass_nerveMap_eq β).symm.trans (homotopyClass_nerveMap_eq α))
  exact congrArg _ (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- A category with an initial object has a weakly contractible nerve. -/
theorem isWeakEquivalence_nerve_of_isInitial {c : C} (hc : Limits.IsInitial c) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve C)) :=
  isWeakEquivalence_nerve_of_contraction (T := (Functor.const C).obj c)
    { app := fun X => hc.to X
      naturality := fun _ _ _ => hc.hom_ext _ _ } (𝟙 _)

end HigherCat
