import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.FurtherNotions.StableExample.FreeModule

/-!
# The derived infinity-category of a nonzero ring is not zero

The ring itself, in degree zero, has homology that is not zero, so it is no initial object.

## Main results

* `FurtherNotions.StableExample.exists_not_isHomInitial_derived`
-/

universe u

open CategoryTheory SSet InfinityCat InfinityCat.DerivedHo FurtherTheory.DerivedInfinityCategory

namespace FurtherNotions.StableExample

/-- The derived infinity-category of modules over a nonzero ring has an object that is not zero. -/
theorem exists_not_isHomInitial_derived (R : Type u) [Ring R] [Nontrivial R] :
    ∃ x, ¬ IsHomInitial (derivedInfinityCategory (ModuleCat.{u} R)) x := by
  obtain ⟨x, -, ⟨e⟩, -⟩ := exists_isCompactGenerator R
  have hC := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  have := hC.quasicategory
  refine ⟨x, fun hx => not_subsingleton R (ModuleCat.subsingleton_of_isZero (.of_iso ?_ e.symm))⟩
  have h := (exactAt_of_isZeroVertex (isZeroVertex_of_isStronglyInitial hC.exists_zero
    (isStronglyInitial_of_isHomInitial hx)) 0).isZero_homology
  exact h.of_iso (homologyReindexIso _ _ _ (by simp)).symm

end FurtherNotions.StableExample
