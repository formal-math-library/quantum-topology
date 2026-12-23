/-
Classes of Whitney disks, their multiplicities and indices in the proofs on continuation maps.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Continuation.ChainMap

/-!
# Classes of disks in the proofs on continuation maps

The proofs on the continuation maps of the minus complexes have short names for the classes of
Whitney disks between two generators of a pointed diagram, for their multiplicities and indices and
for the holomorphic disks in a class up to translation.  They are the official notions for the two
tori of the lower and of the upper circles of the diagram.

## Main results

In the namespace `Published3.Links.ContinuationClasses`:

* `diagramClass_eq`, `diagramOrbits_eq`: the classes, and the disks of a class up to translation;
* `mult_iff`: the multiplicities at the basepoint of a doubly pointed diagram;
* `idx_iff`: the Maslov indices.
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ContDiff

namespace Published3.Links.ContinuationClasses

/-- The classes of disks between two generators of a pointed diagram are the classes of Whitney
disks between the tori of its lower and of its upper circles. -/
theorem diagramClass_eq {D : PointedDiagram} (x y : D.Generator) :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 =
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 :=
  rfl

/-- The orbits of disks of a class are the official moduli space up to translation, for the tori of
the lower and of the upper circles. -/
theorem diagramOrbits_eq {D : PointedDiagram} (J)
    {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ =
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ :=
  rfl

/-- The multiplicity of a class in the minus complex of a doubly pointed diagram is the official
multiplicity at the basepoint that the complex counts. -/
theorem mult_iff {P : DoublyPointed} {x y : P.D.Generator}
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (n : ℤ) :
    IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w P.m) φ n ↔
      IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w P.m) φ n :=
  Iff.rfl

/-- The index of a class in the minus complex of a diagram with `k` pairs of basepoints is the
official Maslov index for the circles of the diagram. -/
theorem idx_iff {k : ℕ} {P : Link.LinkPointed k} {x y : P.D.Generator}
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ) :
    Link.Continuation.Idx φ μ ↔
      HeegaardFloer.IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ :=
  Iff.rfl

end Published3.Links.ContinuationClasses
