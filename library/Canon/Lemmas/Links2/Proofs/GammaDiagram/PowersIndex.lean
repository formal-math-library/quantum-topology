import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.Published2.GammaDiagram.Index

/-!
# The index category of symmetric monoidal `n`-fold Segal spaces

The proofs on powers of a symmetric monoidal `n`-fold Segal space have their own name for the
category `Γ × (Δ^op)^n` on which these spaces are diagrams.

## Main results

* `Published2.Links.GammaDiagram.powersIndex_eq`: it is the official category.
-/

open CategoryTheory

namespace Published2.Links.GammaDiagram

/-- **The index category of the proofs on powers is the official one**, with the same objects,
morphisms, identities and compositions. -/
theorem powersIndex_eq (n : ℕ) :
    Cat.of (CobordismLow.Powers.Index n) = Cat.of (Published2.GammaDiagram.Index n) :=
  rfl

end Published2.Links.GammaDiagram
