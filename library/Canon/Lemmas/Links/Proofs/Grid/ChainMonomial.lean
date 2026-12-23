import Canon.Lemmas.Grid.DifferentialSq
import Canon.Published3.Grid.Multiplicity

/-!
# The monomial of a two-chain of a grid

The proof that the differential of the grid complex squares to zero weights every two-chain of the
grid by `Grid.Diagram.chainMonomial`, and the maps between grid complexes count a domain with
`Published3.Grid.uMonomial`. The two monomials are equal, for every two-chain and over every
commutative ring.
-/

namespace Published.Links.ChainMonomial

/-- **`Grid.Diagram.chainMonomial` agrees with `Published3.Grid.uMonomial`.** For every grid
diagram `G` and every two-chain `c` of the grid, with or without negative multiplicities, both are
the product of the variables `U_i`, each raised to the multiplicity of `c` at the `O` of column
`i`. -/
theorem chainMonomial_eq_uMonomial {n : ℕ} (G : _root_.Grid.Diagram n) (k : Type*) [CommRing k]
    (c : Fin n × Fin n → ℤ) : G.chainMonomial k c = Published3.Grid.uMonomial k G c :=
  rfl

end Published.Links.ChainMonomial
