/-
The realisation of a finite ordered complex: its vertices and maps in the proofs and officially.
-/
import Canon.Lemmas.Links2.SimplicialRealization
import Canon.Other.Proofs.Lemmas.Manifold.TriangulationSplit

/-!
# Vertices and maps of the realisation of a finite complex

The proofs realise a complex with a finite set of vertices as a union of faces of the standard
simplex, and this subspace is homeomorphic to the official geometric realisation. The homeomorphism
takes the points at the vertices to each other, and the map that an embedding of vertices induces is
the official map of realisations.

## Main results

* `Published2.Links.SimplicialComplex.realizationHomeomorph`
* `Published2.Links.SimplicialComplex.realizationHomeomorph_vertexPoint`
* `Published2.Links.SimplicialComplex.realizationHomeomorph_map`
-/

noncomputable section

namespace Published2.Links.SimplicialComplex

variable {V W : Type}

/-- The official realisation of a complex with finitely many vertices is the subspace of the
proofs. -/
def realizationHomeomorph [Fintype V] (K : AbstractSimplicialComplex V) :
    SimplicialRealization K.toPreAbstractSimplicialComplex ≃ₜ Canon.geometricRealization K :=
  SimplicialRealization.stdHomeomorph K.toPreAbstractSimplicialComplex

variable [DecidableEq V]

/-- **Points at vertices.** For every vertex of a finite complex the two points of the realisation
correspond. -/
theorem realizationHomeomorph_vertexPoint [Fintype V] (K : Canon.OrderedSimplicialComplex V)
    (v : V) :
    realizationHomeomorph K.toAbstractSimplicialComplex
        (SimplicialRealization.vertexPoint v (K.singleton_mem v)) =
      K.vertexPoint v :=
  Subtype.ext (Finsupp.single_eq_pi_single v 1)

/-- An embedding of vertices is a combinatorial map from the faces that it carries to faces. -/
theorem isCombinatorial_pullback [DecidableEq W] (K : Canon.OrderedSimplicialComplex V)
    (e : W ↪ V) :
    (K.pullback e).IsCombinatorial K.toPreAbstractSimplicialComplex e := fun s hs => by
  rw [← Finset.map_eq_image]
  exact hs

/-- The weights of the image of a point under the official map of realisations. -/
theorem weights_map [Fintype W] {K : PreAbstractSimplicialComplex W}
    {L : PreAbstractSimplicialComplex V} {f : W → V} (hf : K.IsCombinatorial L f)
    (x : SimplicialRealization K) (v : V) :
    (SimplicialRealization.map f hf x).1.weights v = ∑ w with f w = v, x.1.weights w := by
  refine (Finsupp.sum_apply ..).trans ((Finsupp.sum_fintype _ _ fun _ => ?_).trans ?_)
  · rw [Finsupp.single_zero, Finsupp.zero_apply]
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ => Finsupp.single_apply

/-- **Maps of realisations.** For every embedding of a finite set of vertices into the vertices of a
finite complex the two maps of the realisations correspond. -/
theorem realizationHomeomorph_map [Fintype V] [Fintype W] [DecidableEq W]
    (K : Canon.OrderedSimplicialComplex V) (e : W ↪ V)
    (x : SimplicialRealization (K.pullback e).toPreAbstractSimplicialComplex) :
    realizationHomeomorph K.toAbstractSimplicialComplex
        (SimplicialRealization.map e (isCombinatorial_pullback K e) x) =
      Canon.OrderedSimplicialComplex.realizationMap e
        (realizationHomeomorph (K.pullback e).toAbstractSimplicialComplex x) :=
  Subtype.ext (funext fun v => (weights_map _ x v).trans
    (Canon.OrderedSimplicialComplex.realizationMap_apply e
      (realizationHomeomorph (K.pullback e).toAbstractSimplicialComplex x) v).symm)

end Published2.Links.SimplicialComplex
