import Canon.Lemmas.Khovanov.CubeComparison
import Canon.Khovanov.EdgeMap

/-!
# The coefficients of an edge of the Khovanov cube and the edge maps

The table of coefficients `KhovanovB.PlanarCube.edgeEntry` and the linear map
`KhovanovB.edgeMap` describe the maps of the edges that change one crossing.  On a code all of
whose edges merge two circles or split one, planar codes for example, the table is the matrix of
the map.  On an arbitrary code the map ignores the edges that do neither.
-/

namespace Published3.Links.EdgeEntry

open KhovanovB Diagram

variable {D : PD}

/-- The two conditions on the labels of the circles that avoid a crossing are the same: one looks
at the circles through all arcs, the other treats components without crossings separately. -/
theorem forall_label_iff (c : D.Crossing) (x y : EnhancedState D) :
    (∀ z : D.Edge, D.circleOf x.state z ≠ D.dartCircle x.state (c, 0) →
        D.circleOf x.state z ≠ D.dartCircle x.state (c, 2) →
        y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z)) ↔
      (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
        D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
        y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) :=
  (forall_edge_label_iff x y _ _).trans (and_congr_right fun _ => forall_congr' fun l =>
    ⟨fun h => h (D.dartCircle_ne_loopCircle x.state _ l).symm
      (D.dartCircle_ne_loopCircle x.state _ l).symm, fun h _ _ => h⟩)

/-- The entries of the table and those of the edge maps agree, except that the edge map is zero
on an edge that neither merges two circles nor splits one. -/
theorem edgeIncidence_eq_ite (c : D.Crossing) (x y : EnhancedState D) :
    edgeIncidence mulCoeff comulCoeff D c x y =
      if (D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ↔
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2)) then
        PlanarCube.edgeEntry D c (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y)
      else 0 := by
  have hm : (mulCoeff : Bool → Bool → Bool → ℤ) = CubeCommutes.mulCoeff :=
    funext fun x => funext fun y => funext fun z => mulCoeff_eq_cube x y z
  have hΔ : (comulCoeff : Bool → Bool → Bool → ℤ) = CubeCommutes.comulCoeff :=
    funext fun x => funext fun y => funext fun z => comulCoeff_eq_cube x y z
  unfold edgeIncidence PlanarCube.edgeEntry CubeCommutes.edgeEntry CubeCommutes.edgeCoeff
  simp only [EnhancedState.equivSigma, Equiv.coe_fn_mk, ← hm, ← hΔ, PD.circleOf_edgeOf,
    forall_label_iff c x y, ite_and]
  by_cases h1 : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) <;>
    by_cases h2 : D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false, iff_false,
      iff_true, ite_self]

/-- The coefficient of `y` in the image of `x` under the maps of the edges that change the
crossing `c` is the entry of the table at `x`, `y`, if the edge merges two circles or splits one,
and zero otherwise.  In a planar code every edge merges or splits, and the table is the matrix of
the edge maps. -/
theorem edgeMap_eq_edgeEntry (R : Type*) [CommRing R] (c : D.Crossing) (x y : EnhancedState D) :
    (edgeMap R D c (Pi.single x 1) y =
      if (D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ↔
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2)) then
        (PlanarCube.edgeEntry D c (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) : R)
      else 0) ∧
    (D.IsPlanar → edgeMap R D c (Pi.single x 1) y =
      (PlanarCube.edgeEntry D c (EnhancedState.equivSigma D x)
        (EnhancedState.equivSigma D y) : R)) := by
  have h : edgeMap R D c (Pi.single x 1) y = (edgeIncidence mulCoeff comulCoeff D c x y : R) := by
    simp [edgeMap]
  have h' := edgeIncidence_eq_ite c x y
  refine ⟨?_, fun hD => ?_⟩
  · rw [h, h']
    split_ifs
    · rfl
    · exact Int.cast_zero
  · rw [h, h']
    by_cases hxy : x.state c = false ∧ y.state = Function.update x.state c true
    · rw [if_pos]
      rcases (isMergeSplit_of_isPlanar hD).mergeOrSplit x.state y.state c hxy.1 hxy.2 with
        ⟨h1, h2, -⟩ | ⟨h2, h1, -⟩
      · exact iff_of_false h1 (not_not.2 h2)
      · exact iff_of_true h1 h2
    · have h0 : PlanarCube.edgeEntry D c (EnhancedState.equivSigma D x)
          (EnhancedState.equivSigma D y) = 0 := if_neg hxy
      rw [h0, ite_self]

end Published3.Links.EdgeEntry
