import Canon.Bridge.Proofs.KneserMilnor.Count.Skeleton
import Canon.Published2.SimplicialSkeleton

/-!
# Skeletons and boundaries of simplices

In the proof of the theorem of Kneser and Milnor, `KneserMilnor.skeleton K k` is counted by the
number `k` of vertices, the official `Published2.SimplicialSkeleton.skeleton K q` by the dimension
`q` of the simplices.  The boundary of a simplex is the union of its facets there, and officially
the union of all its proper faces.

## Main results

* `Published2.Links.KneserMilnor.skeleton_succ`, `Published2.Links.KneserMilnor.skeleton_zero`:
  the skeletons agree.
* `Published2.Links.KneserMilnor.faceRim_eq_simplexBoundary`: the boundaries agree.
-/

open Geometry

namespace Published2.Links.KneserMilnor

open SimplicialSkeleton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Skeletons agree.**  The union of the simplices with at most `q + 1` vertices is the official
`q`-skeleton, for every complex. -/
theorem skeleton_succ (K : SimplicialComplex ℝ E) (q : ℕ) :
    _root_.KneserMilnor.skeleton K (q + 1) = skeleton K q :=
  rfl

/-- The one skeleton of the proof that is no official skeleton, that of the simplices without
vertices, is empty. -/
theorem skeleton_zero (K : SimplicialComplex ℝ E) : _root_.KneserMilnor.skeleton K 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hs, h, _⟩ =>
    (K.nonempty_of_mem_faces hs).card_pos.not_ge h

/-- **Boundaries of simplices agree.**  The union of the facets of a simplex is its official
boundary, the union of its proper faces. -/
theorem faceRim_eq_simplexBoundary [DecidableEq E] (t : Finset E) :
    _root_.KneserMilnor.faceRim t = simplexBoundary ℝ t := by
  ext x
  constructor
  · rintro ⟨v, hv, hx⟩
    exact ⟨t.erase v, Finset.erase_ssubset hv, hx⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨v, hv, hvs⟩ := Finset.exists_of_ssubset hs
    exact ⟨v, hv, convexHull_mono (Finset.coe_subset.2 fun y hy =>
      Finset.mem_erase.2 ⟨ne_of_mem_of_not_mem hy hvs, hs.1 hy⟩) hx⟩

end Published2.Links.KneserMilnor
