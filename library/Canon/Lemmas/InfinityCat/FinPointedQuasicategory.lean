import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# Quasi-categories over the nerve of the finite pointed sets

`SSet.finPointedNerve` is a quasi-category, and so is every simplicial set with an inner
fibration to it, in particular every ∞-operad.

## Main results

* `SSet.quasicategory_of_innerFibrations_finPointedNerve`: the source of an inner fibration to
  `N(Fin∗)` is a quasi-category.
-/

universe u

open CategoryTheory Simplicial

namespace SSet

/-- The source of an inner fibration to `N(Fin∗)` is a quasi-category. -/
theorem quasicategory_of_innerFibrations_finPointedNerve {X : SSet.{u}}
    (f : X ⟶ finPointedNerve.{u}) (hf : innerFibrations f) : Quasicategory X :=
  (InfinityCat.quasicategory_iff_innerFibrations (ψ := Iso.refl X)
    (p := f) (q := f ≫ InfinityCat.nfinIso.inv) (by simp)).2 hf

end SSet
