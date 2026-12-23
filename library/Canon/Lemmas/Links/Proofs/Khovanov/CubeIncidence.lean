import Canon.Lemmas.SharedLemmasB.RankTwoIncidence

/-!
# The incidence numbers of the cube of a rank two Frobenius system

`KhovanovB.CubeFace.cubeIncidenceOver` gives the incidence numbers of any cube of circles on a set
of points, for any structure constants of a product and a coproduct, with the standard signs of the
edges. `KhovanovB.rankTwoIncidence` gives those of the cube of smoothings of a link diagram, for the
algebra `R[X]/(X² - hX - t)` and any sign assignment of the edges.

The second is the first for the cube of circles of the diagram, whose points are the arcs of the
diagram, and for the structure constants of this algebra. The two are equal exactly when the sign
assignment is the standard one on the edges of the cube, and for every sign assignment they are
conjugate by a diagonal matrix of signs.

## Main definitions

* `Published.Links.RankTwoCube.circleIncidence`: the incidence numbers of the cube of circles of a
  diagram, on its enhanced states.

## Main results

* `Published.Links.RankTwoCube.rankTwoIncidence_eq`: the two agree for the standard signs.
* `Published.Links.RankTwoCube.rankTwoIncidence_eq_iff`: the sign assignments for which they agree.
* `Published.Links.RankTwoCube.exists_rankTwoIncidence_eq`: they are conjugate for every sign
  assignment.
-/

namespace Published.Links.RankTwoCube

open Diagram KhovanovB

variable {R : Type*} [CommRing R] {D : PD} {σ : D.State → D.Crossing → ℤ}

/-- The incidence numbers `KhovanovB.CubeFace.cubeIncidenceOver` of the cube of circles that the
smoothings of the diagram `D` form on its arcs, for the structure constants of the algebra
`R[X]/(X² - hX - t)` in the basis `1`, `X`, between two enhanced states of `D`. The two arcs at a
crossing pass through its darts `0` and `2`. -/
def circleIncidence (h t : R) (D : PD) (x y : EnhancedState D) : R :=
  CubeFace.cubeIncidenceOver D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    (rankTwoMulCoeff h t) (rankTwoComulCoeff h t) (EnhancedState.equivSigma D x)
    (EnhancedState.equivSigma D y)

/-- The standard signs of the edges are a sign assignment of the cube of a diagram. -/
theorem isSignAssignment_edgeSign (D : PD) : IsSignAssignment D edgeSign :=
  ⟨fun _ _ => neg_one_pow_eq_or ℤ _,
    fun s _ _ hne hc hc' => CubeCommutes.edgeSign_antisymm s hne hc hc'⟩

/-- **The two incidence numbers agree.** For the standard signs of the edges the numbers
`KhovanovB.rankTwoIncidence` of a diagram are the numbers `KhovanovB.CubeFace.cubeIncidenceOver` of
the cube of circles of the diagram. -/
theorem rankTwoIncidence_eq (h t : R) (D : PD) :
    rankTwoIncidence h t D edgeSign (isSignAssignment_edgeSign D) = circleIncidence h t D :=
  funext₂ (FurtherNotions.rankTwoIncidence_edgeSign h t D _)

/-- Between the two ends of an edge of the cube `KhovanovB.rankTwoIncidence` is the sign of the edge
times its coefficient. -/
theorem rankTwoIncidence_edge (h t : R) (hσ : IsSignAssignment D σ) {x y : EnhancedState D}
    {c : D.Crossing} (hc : x.state c = false) (hy : y.state = Function.update x.state c true) :
    rankTwoIncidence h t D σ hσ x y = σ x.state c * rankTwoEdgeCoeff h t D c x y := by
  refine Finset.sum_eq_single c (fun c' _ hne => ?_) fun hc' => absurd (Finset.mem_univ c) hc'
  rw [rankTwoEdgeCoeff, if_neg, mul_zero]
  rintro ⟨hc', hy', -⟩
  exact hne (CubeFace.eq_of_update_eq_update hc (hy.symm.trans hy')).symm

/-- Every edge of the cube of a diagram has a coefficient equal to one. -/
theorem exists_rankTwoEdgeCoeff_eq_one (h t : R) (D : PD) {s : D.State} {c : D.Crossing}
    (hc : s c = false) :
    ∃ b : Bool, rankTwoEdgeCoeff h t D c ⟨s, fun _ => b⟩
      ⟨Function.update s c true, fun _ => b⟩ = 1 := by
  rcases D.isPlanar.circleOf_merge_or_split s c hc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · refine ⟨false, ?_⟩
    rw [rankTwoEdgeCoeff, if_pos ⟨hc, rfl, fun _ _ _ => rfl, fun _ => rfl⟩, if_pos ⟨h1, h2⟩]
    simp [rankTwoMulCoeff]
  · refine ⟨true, ?_⟩
    rw [rankTwoEdgeCoeff, if_pos ⟨hc, rfl, fun _ _ _ => rfl, fun _ => rfl⟩,
      if_neg fun hh => hh.1 h1, if_pos ⟨h1, h2⟩]
    simp [rankTwoComulCoeff]

/-- **The sign assignments for which the two agree.** The numbers `KhovanovB.rankTwoIncidence` for
the sign assignment `σ` are the numbers `KhovanovB.CubeFace.cubeIncidenceOver` of the cube of
circles of the diagram exactly when, in the ring, `σ` is the standard sign on every edge. -/
theorem rankTwoIncidence_eq_iff (h t : R) (hσ : IsSignAssignment D σ) :
    rankTwoIncidence h t D σ hσ = circleIncidence h t D ↔
      ∀ s c, s c = false → (σ s c : R) = edgeSign s c := by
  rw [← rankTwoIncidence_eq h t D]
  constructor
  · intro heq s c hc
    obtain ⟨b, hb⟩ := exists_rankTwoEdgeCoeff_eq_one h t D hc
    have key := congrFun₂ heq ⟨s, fun _ => b⟩ ⟨Function.update s c true, fun _ => b⟩
    rwa [rankTwoIncidence_edge h t _ hc rfl, rankTwoIncidence_edge h t _ hc rfl, hb, mul_one,
      mul_one] at key
  · refine fun heq => funext₂ fun x y => Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : x.state c = false
    · rw [heq _ _ hc]
    · rw [rankTwoEdgeCoeff, if_neg fun hh => hc hh.1, mul_zero, mul_zero]

/-- For every sign assignment `σ` of the cube of a diagram there are signs `η` of the smoothings
such that the numbers `KhovanovB.rankTwoIncidence` are the numbers
`KhovanovB.CubeFace.cubeIncidenceOver` of the cube of circles of the diagram, multiplied by the
signs of the two smoothings. The signs `η` do not depend on the algebra. -/
theorem exists_rankTwoIncidence_eq (hσ : IsSignAssignment D σ) :
    ∃ η : D.State → ℤ, (∀ s, η s * η s = 1) ∧ ∀ (h t : R) (x y : EnhancedState D),
      rankTwoIncidence h t D σ hσ x y = η x.state * circleIncidence h t D x y * η y.state :=
  FurtherNotions.exists_rankTwoIncidence_eq D hσ

end Published.Links.RankTwoCube
