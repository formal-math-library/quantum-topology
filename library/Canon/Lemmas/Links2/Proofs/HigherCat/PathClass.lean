import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PathHom
import Canon.HigherCat.LoopAction
import Canon.Published2.SegalHomotopy

/-!
# Morphisms given by path components and by paths

In the homotopy category of a Segal space the path components of the mapping spaces are the
morphisms.  `CobordismLow.DimensionOne.classHom` and `Published2.SegalHomotopy.classHom` both send a
path component to this morphism; the official version does so in all universes and for simplicial
spaces with several directions.  In the same way `CobordismLow.DimensionOne.pathHom` and
`HigherCat.hoCat.homOfPath` both send a path of objects to its morphism.

## Main results

* `classHom_eq`: the two morphisms of a path component are equal.
* `pathHom_eq_homOfPath`: the two morphisms of a path of objects are equal.
-/

open CategoryTheory Simplicial MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

namespace Published2.Links.PathClass

variable {X : NUpleSimplicialSpace.{0} 1} {x y : X.Obj}

/-- **A path component of a mapping space gives the same morphism in both versions.** -/
theorem classHom_eq (c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) :
    CobordismLow.DimensionOne.classHom c = SegalHomotopy.classHom c :=
  rfl

/-- **A path of objects gives the same morphism in both versions**, for every path `p` from `x` to
`y` in a simplicial space whose spaces of arrows and of pairs of objects are Kan complexes.  The
proofs move the identity of `x` along `p`; the official version takes the class of the degenerate
arrow at `x` with the path `p` at its target. -/
theorem pathHom_eq_homOfPath [SSet.KanComplex (X.zeroSlice _⦋1⦌)]
    [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)] (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)) :
    CobordismLow.DimensionOne.pathHom p h₀ h₁ = hoCat.homOfPath p h₀ h₁ :=
  CobordismLow.DimensionOne.pathHom_eq p h₀ h₁

end Published2.Links.PathClass
