import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.CubeCommutes
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Homology.DifferentialModule

/-!
# The cube of a planar diagram as an abstract cube of resolutions

`KhovanovB.cubeIncidence m Δ D` is written on the enhanced states of a diagram `D`, with the
condition on the labels stated for the circles through the darts and for the components without
crossings, and with the value zero on an edge of the cube that neither merges two circles nor
splits one.  For a planar diagram every edge merges or splits, and the matrix is the incidence
matrix `KhovanovB.CubeCommutes.cubeIncidence` of the abstract cube of resolutions whose points
are the arcs of `D`, whose circles are the circles of the states of `D`, and whose two points at
the crossing `c` are the arcs through the darts `(c, 0)` and `(c, 2)`.

## Main results

* `KhovanovB.cubeIncidence_eq_of_isPlanar`: the two incidence matrices agree on a planar diagram,
  for all structure constants.
* `KhovanovB.homologyCongrSigma`: the homology `ker / im` of a matrix differential on enhanced
  states is that of the same matrix written on pairs of a state and a labelling.
-/

namespace KhovanovB

open Diagram

variable {D : PD}

/-- The condition on the labels in `KhovanovB.edgeIncidence`, stated for the circles through the
darts and for the components without crossings, is the condition for the circles of all arcs. -/
theorem label_condition_iff (c : D.Crossing) (sx sy : D.State) (lx : D.Circle sx → Bool)
    (ly : D.Circle sy → Bool) :
    ((∀ d : D.Dart, D.dartCircle sx d ≠ D.dartCircle sx (c, 0) →
        D.dartCircle sx d ≠ D.dartCircle sx (c, 2) →
        ly (D.dartCircle sy d) = lx (D.dartCircle sx d)) ∧
      ∀ l : Fin D.loops, ly (D.loopCircle sy l) = lx (D.loopCircle sx l)) ↔
    ∀ z : D.Edge, D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 0)) →
      D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 2)) →
      ly (D.circleOf sy z) = lx (D.circleOf sx z) := by
  constructor
  · rintro ⟨h1, h2⟩ z
    induction z using D.edge_cases with
    | dart d => exact h1 d
    | loop i =>
      intro _ _
      exact h2 i
  · intro h
    refine ⟨fun d => h (D.edgeOf d), fun l => h (Sum.inr l) ?_ ?_⟩
    · exact (D.dartCircle_ne_loopCircle sx _ l).symm
    · exact (D.dartCircle_ne_loopCircle sx _ l).symm

/-- **The cube of a planar diagram.** On a planar diagram the matrix `KhovanovB.cubeIncidence` is
the incidence matrix of the abstract cube of resolutions on the arcs of the diagram, for all
structure constants `m` and `Δ`. -/
theorem cubeIncidence_eq_of_isPlanar (h : D.IsPlanar) (m Δ : Bool → Bool → Bool → ℤ)
    (x y : EnhancedState D) :
    cubeIncidence m Δ D x y =
      CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        m Δ (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) := by
  obtain ⟨sx, lx⟩ := x
  obtain ⟨sy, ly⟩ := y
  unfold cubeIncidence CubeCommutes.cubeIncidence
  refine Finset.sum_congr rfl fun c _ => ?_
  show edgeSign sx c * edgeIncidence m Δ D c ⟨sx, lx⟩ ⟨sy, ly⟩ =
    if sx c = false ∧ sy = Function.update sx c true ∧
        ∀ z : D.Edge, D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 0)) →
          D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 2)) →
          ly (D.circleOf sy z) = lx (D.circleOf sx z) then
      CubeCommutes.edgeSign sx c *
        (if D.circleOf sx (D.edgeOf (c, 0)) = D.circleOf sx (D.edgeOf (c, 2)) then
          Δ (lx (D.circleOf sx (D.edgeOf (c, 0)))) (ly (D.circleOf sy (D.edgeOf (c, 0))))
            (ly (D.circleOf sy (D.edgeOf (c, 2))))
        else
          m (lx (D.circleOf sx (D.edgeOf (c, 0)))) (lx (D.circleOf sx (D.edgeOf (c, 2))))
            (ly (D.circleOf sy (D.edgeOf (c, 0)))))
    else 0
  unfold edgeIncidence
  by_cases H : sx c = false ∧ sy = Function.update sx c true ∧
      ∀ z : D.Edge, D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 0)) →
        D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 2)) →
        ly (D.circleOf sy z) = lx (D.circleOf sx z)
  · rw [if_pos H, if_pos ⟨H.1, H.2.1, (label_condition_iff c sx sy lx ly).2 H.2.2⟩]
    obtain ⟨hc, rfl, -⟩ := H
    congr 1
    rcases h.circleOf_merge_or_split sx c hc with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
    · rw [if_neg k1, if_pos ⟨k1, k2⟩]
      rfl
    · rw [if_pos k1, if_neg (fun h' => h'.1 k1), if_pos ⟨k1, k2⟩]
      rfl
  · rw [if_neg H, if_neg, mul_zero]
    rintro ⟨h1, h2, h3, h4⟩
    exact H ⟨h1, h2, (label_condition_iff c sx sy lx ly).1 ⟨h3, h4⟩⟩

/-- The homology `ker / im` of a matrix differential on the enhanced states of a diagram is the
homology of the same matrix written on pairs of a state and a labelling of its circles. -/
def homologyCongrSigma {R : Type*} [CommRing R] [Fintype (Σ s : D.State, D.Circle s → Bool)]
    (L' : Matrix (EnhancedState D) (EnhancedState D) R)
    (L : Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) R)
    (h : ∀ x y, L' x y = L (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y)) :
    (LinearMap.ker L'.vecMulLinear ⧸
      (LinearMap.range L'.vecMulLinear).submoduleOf (LinearMap.ker L'.vecMulLinear)) ≃ₗ[R]
    (LinearMap.ker L.vecMulLinear ⧸
      (LinearMap.range L.vecMulLinear).submoduleOf (LinearMap.ker L.vecMulLinear)) :=
  DifferentialModule.homologyCongrOfEquiv (EnhancedState.equivSigma D) L' L h

end KhovanovB
