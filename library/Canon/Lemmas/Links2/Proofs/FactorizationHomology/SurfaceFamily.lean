import Canon.Bridge.Proofs.FactorizationHomology.Beta.Adapter
import Canon.Published2.SurfaceFamily

/-!
# Finite families of oriented surfaces

The proofs on factorization homology work with the category of finite families of oriented surfaces.
It is the official category `Published2.SurfaceFamily`, for oriented surfaces.

## Main results

* `Published2.Links.FactorizationHomology.surfaceFam_eq`
-/

open CategoryTheory FactorizationHomology.Bridge

universe w

namespace Published2.Links.FactorizationHomology

/-- The category of finite families of oriented surfaces in the proofs is the official one. -/
theorem surfaceFam_eq : Cat.of SurfaceFam.{w} = Cat.of (SurfaceFamily.{w + 1} false) :=
  rfl

end Published2.Links.FactorizationHomology
