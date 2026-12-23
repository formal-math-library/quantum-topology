import Canon.Lemmas.InfinityCat.SpanDiagram.Simplices
import Canon.Lemmas.InfinityCat.SpanDiagram.Tuples
import Canon.Lemmas.IntegralTransform.Surface.Chains

/-!
# Diagrams of tuples on the intervals of a chain

A diagram on the entries of a chain of pointed sets, contravariant as mapping objects out of the
spaces of a chain of bordisms are, gives a diagram of tuples on the intervals of the chain: over
`[l, b]` the tuple has the pointed set at `b` for positions.  Its backward legs keep positions.

## Main definitions

* `IntegralTransform.Surface.tupleDiagram E`
-/

universe v w t

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace IntegralTransform.Surface

variable {N M : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}} {D : Type w} [Category.{v} D]
  (E : (ChainEntry V)ᵒᵖ ⥤ D)

/-- The entry of a position over an interval. -/
abbrev ChainEntry.ofShape (x : SpanShape.{t} N) (r : Fin (V.obj x.last).card) : ChainEntry V :=
  ⟨x.first, x.last, x.first_le_last, r⟩

/-- An interval in another with a position that goes to one of the other gives an inequality of
entries. -/
theorem ChainEntry.ofShape_le {x y : SpanShape.{t} N} (h : x ≤ y) {i j}
    (e : V.map (homOfLE h.2) i = some j) : ofShape (V := V) x i ≤ ofShape y j :=
  ⟨h.1, h.2, e⟩

/-- **The diagram of tuples on the intervals.** -/
def tupleDiagram : SpanShape.{t} N ⥤ PointedTuple D where
  obj x := ⟨V.obj x.last, fun r => E.obj (op (ChainEntry.ofShape x r))⟩
  map φ :=
    { index := V.map (homOfLE (leOfHom φ).2)
      map := fun i j h => E.map (homOfLE (ChainEntry.ofShape_le (leOfHom φ) h)).op }
  map_id x := PointedTuple.Hom.ext' (V.map_id x.last) fun i j hf hg => by
    obtain rfl : i = j := Option.some.inj hg
    exact E.map_id _
  map_comp {x y z} φ ψ := PointedTuple.Hom.ext'
    (V.map_comp (homOfLE (leOfHom φ).2) (homOfLE (leOfHom ψ).2)) fun i k hf hg => by
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 hg
      refine Eq.trans ?_ (PointedTuple.Hom.comp_map _ _ hj hk hg).symm
      exact (congrArg E.map (Subsingleton.elim _ _)).trans (E.map_comp _ _)

/-- The positions of the diagram are those of the chain at the last ends. -/
theorem tupleDiagram_comp_toFinPtd :
    tupleDiagram E ⋙ PointedTuple.toFinPtd = SpanShape.lastFunctor N ⋙ V :=
  rfl

/-- The diagram of a chain with selected places is the diagram at the selected intervals. -/
theorem tupleDiagram_select {m : SimplexCategory} {n : SimplexCategory}
    {V : Fin (n.len + 1) ⥤ FinPtd.{w}} (E : (ChainEntry V)ᵒᵖ ⥤ D) (θ : m ⟶ n) :
    SpanShape.map.{t} θ ⋙ tupleDiagram E =
      tupleDiagram ((ChainEntry.select θ.toOrderHom).monotone.functor.op ⋙ E) :=
  rfl

end IntegralTransform.Surface
