/-
The equations for the braiding of the Ising anyons in the proofs.
-/
import Canon.Lemmas.Anyon.Ising.Hexagon
import Canon.Published2.IsingBraiding

/-!
# The equations for the braiding of the Ising anyons

The proofs collect the equations that the first hexagon identity imposes on the exchanges of the
Ising anyons in one statement.  They are the official equations.

## Main results

* `Published2.Links.IsingBraiding.braidingRelations_iff`: the two systems of equations agree.
-/

namespace Published2.Links.IsingBraiding

open Published2.IsingBraiding

/-- **The equations of the first hexagon identity** of the proofs are the official ones, for all
numbers `κ` and `R a b c`. -/
theorem braidingRelations_iff {κ : ℂ} {R : Anyon.Ising → Anyon.Ising → Anyon.Ising → ℂ} :
    Anyon.Ising.BraidingRelations κ R ↔ SolvesFirstHexagon κ R :=
  ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h7, h9, h6, h8, h10⟩,
    fun ⟨h1, h2, h3, h4, h5, h7, h9, h6, h8, h10⟩ =>
      ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10⟩⟩

end Published2.Links.IsingBraiding
