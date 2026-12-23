import Canon.Lemmas.LambdaLattice.Trivial
import Canon.Lemmas.LambdaLattice.VertexLevels
import Canon.Published3.LambdaLattice.LevelVertices
import Canon.Published3.LambdaLattice.TrivialLattice

/-!
# The trivial λ-lattice and the levels of a principal graph

The λ-lattice of the scalars and the finite set of the vertices of a principal graph on a level are
the official ones.

## Main results

* `Published3.Links.TracialLattice.trivial_eq_trivialLattice`: the trivial λ-lattice.
* `Published3.Links.TracialLattice.coe_levelVertices`: the vertices on a level.
-/

namespace Published3.Links.TracialLattice

/-- **The trivial λ-lattice** is the official one. -/
theorem trivial_eq_trivialLattice :
    LambdaLattice.trivial = Published3.TracialLattice.trivialLattice :=
  rfl

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- **The vertices on level `k`** are the official ones. -/
theorem coe_levelVertices (k : ℕ) :
    (L.levelVertices k : Set L.PrincipalVertex) = Published3.TracialLattice.levelVertices L k :=
  (L.finite_setOf_level k).coe_toFinset

end Published3.Links.TracialLattice
