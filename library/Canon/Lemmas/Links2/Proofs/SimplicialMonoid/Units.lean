/-
The units of a simplicial commutative monoid: the two forms agree.
-/
import Canon.HigherCat.Duals.Witnesses.PicardDuals
import Canon.Published2.SimplicialMonoid.Units

/-!
# The units of a simplicial commutative monoid

The invertible part `HigherCat.gammaSpace.units N` of a simplicial commutative monoid `N` is its
official simplicial monoid of units `Published2.SimplicialMonoid.units N` (`units_eq`), with the
same inclusion into `N` (`unitsι_eq`).
-/

universe u

open CategoryTheory HigherCat

namespace Published2.Links.SimplicialMonoid

variable (N : SimplicialObject AddCommMonCat.{u})

/-- **The simplices all of whose vertices have an inverse up to paths are the official units.** -/
theorem units_eq : gammaSpace.units N = Published2.SimplicialMonoid.units N :=
  rfl

/-- **The two inclusions of the units are the same.** -/
theorem unitsι_eq : gammaSpace.unitsι N = Published2.SimplicialMonoid.unitsInclusion N :=
  rfl

end Published2.Links.SimplicialMonoid
