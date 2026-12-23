import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Paste
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalSpace
import Canon.Lemmas.Links2.SegalSpace.Replacement

/-!
# The Segal condition for two arrows

A bisimplicial space has glued triangles in the proofs when a triangle of the first direction is, up
to homotopy and at every level of the second direction, the same as two composable edges. This says
that the official Segal maps for chains of two arrows of the first direction are weak equivalences,
and it holds when the levels are Segal spaces.

## Main results

* `Published2.Links.HigherCat.hasGluedTriangles_iff`: the condition in terms of the Segal maps.
* `Published2.Links.HigherCat.hasGluedTriangles_of_isSegalSpace`: the condition for Segal spaces.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.Links.HigherCat

/-- **Glued triangles and Segal maps.** A simplicial object in simplicial spaces has glued triangles
in the proofs exactly when, at every level of the second direction, the Segal map for chains of
`1 + 1` arrows is a weak equivalence, for a weakly equivalent simplicial space with Kan levels. -/
theorem hasGluedTriangles_iff (X : SimplicialObject (SimplicialObject SSet.{u})) :
    HasGluedTriangles X ↔ ∀ l : SimplexCategoryᵒᵖ,
      ∃ (Y : SimplicialObject SSet.{u}) (f : X ⋙ (evaluation _ _).obj l ⟶ Y),
        (∀ k, SSet.KanComplex (Y.obj k)) ∧ (∀ k, IsWeakEquivalence (f.app k)) ∧
          IsWeakEquivalence (segalMap Y 1) :=
  forall_congr' fun l ↦ (exists_segalMap_one_iff (X ⋙ (evaluation _ _).obj l)).symm

/-- A simplicial object in simplicial spaces has glued triangles in the proofs when every level of
the second direction is a Segal space. -/
theorem hasGluedTriangles_of_isSegalSpace (X : SimplicialObject (SimplicialObject SSet.{u}))
    (h : ∀ l : SimplexCategoryᵒᵖ, IsSegalSpace (X ⋙ (evaluation _ _).obj l)) :
    HasGluedTriangles X :=
  fun l ↦ (h l).isHomotopyPullback_δ

end Published2.Links.HigherCat
