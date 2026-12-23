import Canon.InfinityCat.SymmetricMonoidalCategory

/-!
# The symmetric monoidal infinity-category of a map

A map from a simplicial set to the nerve of pointed finite sets that is a coCartesian
fibration and satisfies the Segal condition is, with its source, a symmetric monoidal
infinity-category.  The examples of such maps, which are instances of
`InfinityCat.IsSymmetricMonoidal`, become objects of the type of symmetric monoidal
infinity-categories in this way.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

/-- The symmetric monoidal infinity-category given by a simplicial set `C` and a map `p` from
`C` to the nerve of pointed finite sets that is a coCartesian fibration and satisfies the
Segal condition. -/
abbrev of {C : SSet.{u}} (p : C ⟶ NFin.{u}) [h : IsSymmetricMonoidal p] :
    SymmetricMonoidalInfinityCategory.{u} :=
  ⟨C, p, h⟩

end SymmetricMonoidalInfinityCategory

end InfinityCat
