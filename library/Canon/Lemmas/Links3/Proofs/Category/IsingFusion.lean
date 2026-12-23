import Canon.Anyon.Basic
import Canon.Other.Proofs.Lemmas.Category.Modular.WeaklyIntegralTables

/-!
# The fusion rules of the Ising anyons

Some proofs use the table `Canon.isingFusion` of the fusion numbers of the Ising category, in the
numbering `1, ψ, σ` of its simple objects. The entries are 1 for the triples of labels allowed by
the official fusion rules `Anyon.Ising.fusion`, and 0 for the others.
-/

namespace Published3.Links.IsingFusion

/-- The numbering `1, ψ, σ` of the Ising anyons; the fermion `ψ` is called `ε` officially. -/
def isingEquiv : Anyon.Ising ≃ Fin 3 where
  toFun
    | .one => 0
    | .ε => 1
    | .σ => 2
  invFun := ![.one, .ε, .σ]
  left_inv := by decide
  right_inv := by decide

/-- **The Ising fusion rules.** The number of the table at `a`, `b`, `c` is 1 if `c` occurs in
`a × b` by the official fusion rules and 0 if it does not. -/
theorem isingFusion_eq (a b c : Anyon.Ising) :
    Canon.isingFusion (isingEquiv a) (isingEquiv b) (isingEquiv c) =
      if Anyon.Ising.fusion a b c then 1 else 0 := by
  revert a b c
  decide

end Published3.Links.IsingFusion
