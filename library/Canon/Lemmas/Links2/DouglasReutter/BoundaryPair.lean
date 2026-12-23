import Canon.Published2.Pseudomanifold.Boundary
import Mathlib.Data.Set.Card

/-!
# A complex and a subcomplex that contains its boundary

* `Published2.DouglasReutter.IsBoundaryPair K L`: the complexes `K`, with a subcomplex `L`, on which
  a state sum with fixed labels on `L` makes sense.
-/

namespace Published2.DouglasReutter

variable {V : Type*}

/-- `K` is a finite complex, `L` is a subcomplex of `K` that contains its boundary as a complex of
dimension four, and at most two 4-simplices of `K` lie on a tetrahedron. -/
structure IsBoundaryPair (K L : PreAbstractSimplicialComplex V) : Prop where
  finite : K.faces.Finite
  le : L ≤ K
  boundary_le : Pseudomanifold.boundary K 4 ≤ L
  ncard_le_two : ∀ t ∈ K.faces, t.card = 4 → {u | u ∈ K.faces ∧ t ⊆ u ∧ u.card = 5}.ncard ≤ 2

end Published2.DouglasReutter
