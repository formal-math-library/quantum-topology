import Canon.LinkPoly.FoamEvaluation.Degree
import Canon.Lemmas.LinkPoly.FoamEvaluation.FiniteCheck

/-!
# The degree of a foam on numbered vertices

For a foam whose vertices are numbered the degree is a sum that can be evaluated: the conditions on
the sides are decidable.

* `GlFoam.Foam.degree_fin`: the degree with decidable conditions.
-/

namespace GlFoam

open Triangulation FiniteCheck

/-- The degree of a foam on numbered vertices, with decidable conditions in its sums. -/
theorem Foam.degree_fin {m : ℕ} (F : Foam (Fin m)) (N : ℕ) :
    F.degree N =
      (∑ e ∈ Finset.univ.image (edge F.vertex),
        (F.topWeight N ((Finset.univ.filter fun s => edge F.vertex s = e).image Prod.fst) +
          ∑ s ∈ Finset.univ.filter (fun s => edge F.vertex s = e ∧ IsThick F.vertex F.prev s),
            F.thinProduct s)) - (∑ t, F.topWeight N {t}) -
      ∑ v ∈ points F.vertex,
        (F.topWeight N (Finset.univ.filter fun t => ∃ k, F.vertex t k = v) +
          (∑ s ∈ Finset.univ.filter (fun s => v ∈ edge F.vertex s ∧ IsThick F.vertex F.prev s),
            F.thinProduct s) /
            max 1 (min 2 ((Finset.univ.filter fun s =>
              v ∈ edge F.vertex s ∧ IsThick F.vertex F.prev s).card : ℤ))) := by
  unfold Foam.degree Foam.vertexWeight Foam.edgeWeight
  congr!

end GlFoam
