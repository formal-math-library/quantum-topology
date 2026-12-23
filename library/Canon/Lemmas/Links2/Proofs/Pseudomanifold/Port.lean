/-
Adjacency around a face in the library `Port` is that of the official dual graph.
-/
import Canon.Lemmas.Links2.Proofs.Pseudomanifold.StarAdjacency
import Canon.Lemmas.Port.Manifold.PL.StarConnected

/-!
# Adjacent faces around a face in the library `Port`

`Port.AdjAround` is the same notion as `Canon.AdjAround`, so it is adjacency in the official dual
graph of the star of the face.

## Main results

* `Published2.Links.Pseudomanifold.adjAround_iff_port`
-/

namespace Published2.Links.Pseudomanifold

open Published2.Pseudomanifold Published2.PureComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Geometry.SimplicialComplex ℝ E}
  {n : ℕ} [DecidableEq E]

/-- In a complex without faces of dimension larger than `n`, two faces are adjacent around `s` in
the sense of `Port.AdjAround` exactly when they are adjacent in the official dual graph of the star
of `s`. -/
theorem adjAround_iff_port (hK : ∀ t ∈ K.faces, t.card ≤ n + 1) (s : K.faces) {a b : Finset E} :
    Port.AdjAround K n s a b ↔
      ∃ (ha : a ∈ facets (K.toPreAbstractSimplicialComplex.simplexStar s) n)
        (hb : b ∈ facets (K.toPreAbstractSimplicialComplex.simplexStar s) n),
        (dualGraph (K.toPreAbstractSimplicialComplex.simplexStar s) n).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
  adjAround_iff hK s

end Published2.Links.Pseudomanifold
