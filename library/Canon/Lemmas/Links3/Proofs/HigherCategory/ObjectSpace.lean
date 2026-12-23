import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.HigherCat.Core
import Canon.Other.Proofs.HigherCategory.SegalSpace.ObjectSpace

/-!
# The space of objects of a diagram over finite pointed sets

A diagram of `n`-uple simplicial spaces over Segal's category `Γ` of finite pointed sets has as
space of objects, `Canon.GammaSpace.objectSpace`, the official space of objects
`HigherCat.NUpleSimplicialSpace.core` of its value at `⟨1⟩`.
-/

open HigherCat

namespace Published3.Links.GammaObjects

/-- **The space of objects** of a diagram on `Γ × (Δ^op)^n` is the official one of the value at
`⟨1⟩` of the functor from `Γ` to `n`-uple simplicial spaces that the diagram is. -/
theorem objectSpace_eq {n : ℕ} (A : Canon.GammaSpace n) :
    A.objectSpace = NUpleSimplicialSpace.core ((Bridge.ofGammaSpace A).obj (1 : ℕ)) :=
  rfl

end Published3.Links.GammaObjects
