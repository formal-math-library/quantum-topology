import Canon.Lemmas.FloerAnalysis.LINK.Continuation.ChainMap

/-!
# Classes and discs in the continuation maps of links

The proof that continuation maps of link Floer complexes are chain maps uses, for two generators of
a diagram with numbered pairs of basepoints, the classes of Whitney discs between them and the
holomorphic discs of a class up to translation. Both are the official notions, for the two tori of
the diagram in its symmetric product.

## Main statements

* `Published2.Links.FloerAnalysis.cls_eq`
* `Published2.Links.FloerAnalysis.orbits_eq`
-/

open scoped Manifold
open Set HeegaardFloer
open FloerAnalysis.Link (LinkPointed)
open FloerAnalysis.Link.Continuation (Cls Orbits)

namespace Published2.Links.FloerAnalysis

variable {k : ℕ} {P : LinkPointed k}

/-- The classes of discs between two generators are the official classes of Whitney disks for the
two tori of the diagram. -/
theorem cls_eq (x y : P.D.Generator) :
    Cls x y = WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
      (x : SymmetricProductSpace P.D.Surface P.D.d) y :=
  rfl

/-- The discs of a class up to translation are the official unparametrised moduli space of this
class, for the same path of almost complex structures. -/
theorem orbits_eq (J : P.Path) {x y : P.D.Generator} (φ : Cls x y) :
    Orbits J φ = unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1 φ :=
  rfl

end Published2.Links.FloerAnalysis
