import Canon.Published2.LinearPresheaf.RestrictedYoneda

/-!
# Cauchy completions and linear presheaves

An object of the Cauchy completion of a small linear category `C` gives a linear presheaf on `C`, by
the morphisms from the objects of `C`. The functor of the proofs is the official restricted Yoneda
functor of the inclusion of `C`, and so the functors to the compact projective presheaves agree.

## Main statements

* `Published2.Links.LinearPresheaf.restrictedYoneda_eq`: the functors to linear presheaves.
* `Published2.Links.LinearPresheaf.compactProjectiveFunctor_eq`: the functors to compact projective
  linear presheaves.
-/

open CategoryTheory

universe w

namespace Published2.Links.LinearPresheaf

variable (k : Type w) [CommRing k] (C : Type w) [SmallCategory C] [Preadditive C] [Linear k C]

/-- The functor from the Cauchy completion of `C` to the linear presheaves on `C` is the official
restricted Yoneda functor of the inclusion of `C`. -/
theorem restrictedYoneda_eq : cauchyCompletion.restrictedYoneda k C =
    Published2.LinearPresheaf.restrictedYoneda k (cauchyCompletion.incl k C) :=
  rfl

/-- The functors from the Cauchy completion of `C` to the compact projective linear presheaves
agree. -/
theorem compactProjectiveFunctor_eq : cauchyCompletion.compactProjectiveFunctor k C =
    Published2.LinearPresheaf.cauchyToCompactProjective k C :=
  rfl

end Published2.Links.LinearPresheaf
