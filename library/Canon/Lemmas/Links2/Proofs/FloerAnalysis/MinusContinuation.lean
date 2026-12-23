import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Joining

/-!
# Classes, discs and solutions for the continuation map of the minus complex

The proof that the minus complexes of two paths are equivalent has short names for the classes of
discs between two generators, for their indices, for the discs of a class up to translation and for
the solutions of the continuation equation of a family of paths.  They are the official notions for
the two tori of the diagram in the symmetric product.

## Main results

* `cls_eq`: the classes are `HeegaardFloer.WhitneyClass`.
* `idx_iff`: the indices are `HeegaardFloer.IsMaslovIndex`.
* `orbits_eq`: the discs up to translation are `HeegaardFloer.unparametrizedModuli`.
* `members_eq`: the solutions are `FloerAnalysis.continuationModuli`.
-/

open scoped Manifold
open HeegaardFloer Set FloerAnalysis

namespace Published2.Links.MinusContinuation

section DoublyPointed

variable {P : DoublyPointed} (x y : P.D.Generator)

/-- The classes of discs between two generators of a doubly pointed diagram are the official
homotopy classes of Whitney disks between these points of the symmetric product, for the two tori
of the diagram. -/
theorem cls_eq : MinusContinuation.Cls x y =
    WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
      (x : SymmetricProductSpace P.D.Surface P.D.d) y :=
  rfl

variable {x y}

/-- The index of a class is its official Maslov index. -/
theorem idx_iff (φ : MinusContinuation.Cls x y) (μ : ℤ) :
    MinusContinuation.Idx φ μ ↔ IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ :=
  Iff.rfl

/-- The discs of a class up to translation are the official unparametrised moduli space of the
class, for every path of almost complex structures. -/
theorem orbits_eq (J : P.Path) (φ : MinusContinuation.Cls x y) :
    MinusContinuation.Orbits J φ = unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J
      (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1 φ :=
  rfl

end DoublyPointed

/-- The solutions of a class, for a family `K` of paths of almost complex structures with a path
`K t` at the time `t`, are the official continuation moduli space of the class for the family
`J_{s,t} = K t s` over the strip. -/
theorem members_eq {D : PointedDiagram} (K : ℝ → MinusContinuation.DiagramPath D)
    (x y : D.Generator) (φ : MinusContinuation.DiagramClass x y) :
    MinusContinuation.Members K x y φ =
      continuationModuli 𝓘(ℝ, Fin D.d → ℂ) (fun s t => K t s) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ :=
  rfl

end Published2.Links.MinusContinuation
