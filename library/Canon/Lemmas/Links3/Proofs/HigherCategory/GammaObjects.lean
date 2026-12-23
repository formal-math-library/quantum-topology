import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable

/-!
# The objects of a diagram over finite pointed sets

A diagram of `n`-uple simplicial spaces over Segal's category of finite pointed sets has as objects,
`Canon.GammaSpace.Object`, the objects of its value at `⟨1⟩` in the official sense,
`HigherCat.NUpleSimplicialSpace.Obj`: the vertices of the space at `([0], …, [0])`.
-/

universe u

open HigherCat

namespace Published3.Links.GammaObjects

/-- **Objects.** The objects of a diagram on `Γ × (Δ^op)^n` are the objects of the value at `⟨1⟩` of
the functor from `Γ` to `n`-uple simplicial spaces that the diagram is. -/
theorem object_eq {n : ℕ} (A : Canon.GammaSpace.{u} n) :
    A.Object = NUpleSimplicialSpace.Obj ((Bridge.ofGammaSpace A).obj (1 : ℕ)) :=
  rfl

end Published3.Links.GammaObjects
