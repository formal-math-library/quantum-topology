/-
The number of branch points at a vertex of a graph of fixed maps.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane

/-!
# Branch numbers

A map with a contracted curve of genus `g` at `0`, where covers of the degrees `d k` end, has
`2 g - 2 + ∑ (d k + 1)` branch points at `0`.

## Main definitions

* `GromovWitten.FixedMaps.branchNumber`: the number of branch points at a vertex.
-/

open GromovWitten.TorusKnotBrane

namespace GromovWitten.FixedMaps

variable {g d h a b e : ℕ}

/-- The **number of branch points at a vertex** of a graph of fixed maps: twice the genus, less two,
and for every cover that ends at the vertex its degree and one. -/
def branchNumber (Γ : FixedGraph g d h a b e) (v : Fin a ⊕ Fin b) : ℕ :=
  2 * (Γ.genus v : ℕ) +
    ∑ k with .inl (Γ.ends k).1 = v ∨ .inr (Γ.ends k).2 = v, ((Γ.degree k : ℕ) + 1) - 2

end GromovWitten.FixedMaps
