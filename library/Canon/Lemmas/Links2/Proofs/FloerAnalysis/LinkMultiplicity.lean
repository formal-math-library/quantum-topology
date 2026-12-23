import Canon.Lemmas.FloerAnalysis.LINK.Continuation.ChainMap

/-!
# Multiplicities of classes of discs at numbered basepoints

The continuation maps of link Floer complexes write `FloerAnalysis.Link.Continuation.Mult i φ n` for
the multiplicity of a class of discs at the numbered basepoint `i`.  This is the official
multiplicity `FloerAnalysis.IsClassMultiplicity` at the point `w i` of the surface.

## Main results

* `mult_iff`: the two notions agree.
-/

open HeegaardFloer Set

namespace Published2.Links.LinkMultiplicity

/-- The number `n` is the multiplicity of a class of Whitney disks at the numbered basepoint `i`
exactly when it is its official multiplicity at this point, for the lower and the upper circles of
the diagram, for all diagrams with numbered basepoints, generators and classes. -/
theorem mult_iff {k : ℕ} {P : FloerAnalysis.Link.LinkPointed k} (i : Fin k) {x y : P.D.Generator}
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (n : ℤ) :
    FloerAnalysis.Link.Continuation.Mult i φ n ↔
      FloerAnalysis.IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.w i) φ n :=
  Iff.rfl

end Published2.Links.LinkMultiplicity
