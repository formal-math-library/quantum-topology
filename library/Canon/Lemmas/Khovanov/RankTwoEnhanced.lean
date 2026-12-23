/-
The rank two complex on enhanced states with any signs is the abstract cube up to signs.
-/
import Canon.Lemmas.Khovanov.RankTwoPlanar
import Canon.Lemmas.Khovanov.RankTwoSigns
import Canon.Lemmas.Khovanov.Incidence

/-!
# From enhanced states to the abstract cube

The edge maps of a planar diagram on enhanced states, summed with the signs of any sign
assignment, form a matrix that the identification of enhanced states with labelled states and
signs of the states carry to the incidence matrix of the abstract cube of circles, with the same
heights and degrees.

## Main results

* `KhovanovB.RankTwo.exists_sign_equivSigma`: the signs.
* `KhovanovB.RankTwo.gr_equivSigma`: heights and degrees correspond.
-/

universe u

namespace KhovanovB

namespace RankTwo

open Diagram

variable {K : Type u} [CommRing K] {D : PD}

/-- The height and the degree of an enhanced state are those of the labelled state it gives. -/
theorem gr_equivSigma (c d : ℤ) (x : Σ s : D.State, D.Circle s → Bool) :
    (((EnhancedState.equivSigma D).symm x).height + c,
        -((EnhancedState.equivSigma D).symm x).qDegree + d) =
      (CubeDegree.height x + c, -CubeDegree.qDegree x + d) := by
  rw [height_eq_cube, qDegree_eq_cube, Equiv.apply_symm_apply]

/-- **Enhanced states and the abstract cube.**  For a planar diagram, edge maps `e` built from `m`
and `Δ` and a sign assignment `σ`, there are signs of the labelled states that conjugate the
matrix `∑ c, σ c * e c` on enhanced states to the incidence matrix of the abstract cube with the
standard signs. -/
theorem exists_sign_equivSigma (h : D.IsPlanar) (m Δ : Bool → Bool → Bool → K)
    (e : D.Crossing → EnhancedState D → EnhancedState D → K)
    (he : ∀ c x y, e c x y = if x.state c = false ∧ y.state = Function.update x.state c true ∧
        (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
          D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
          y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
        ∀ l : Fin D.loops,
          y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) then
      if D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) then
        m (x.label (D.dartCircle x.state (c, 0))) (x.label (D.dartCircle x.state (c, 2)))
          (y.label (D.dartCircle y.state (c, 0)))
      else if D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) then
        Δ (x.label (D.dartCircle x.state (c, 0))) (y.label (D.dartCircle y.state (c, 0)))
          (y.label (D.dartCircle y.state (c, 2)))
      else 0
    else 0)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    ∃ ε : (Σ s : D.State, D.Circle s → Bool) → ℤ, (∀ x, ε x * ε x = 1) ∧ ∀ x y,
      (∑ c, (σ ((EnhancedState.equivSigma D).symm x).state c : K) *
          e c ((EnhancedState.equivSigma D).symm x) ((EnhancedState.equivSigma D).symm y)) *
        (ε y : K) =
      (ε x : K) * ∑ c : D.Crossing,
        if x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
            ∀ z : D.Edge, D.circleOf x.1 z ≠ D.circleOf x.1 (D.edgeOf (c, 0)) →
              D.circleOf x.1 z ≠ D.circleOf x.1 (D.edgeOf (c, 2)) →
              y.2 (D.circleOf y.1 z) = x.2 (D.circleOf x.1 z) then
          (CubeCommutes.edgeSign x.1 c : K) *
            (if D.circleOf x.1 (D.edgeOf (c, 0)) = D.circleOf x.1 (D.edgeOf (c, 2)) then
              Δ (x.2 (D.circleOf x.1 (D.edgeOf (c, 0)))) (y.2 (D.circleOf y.1 (D.edgeOf (c, 0))))
                (y.2 (D.circleOf y.1 (D.edgeOf (c, 2))))
            else
              m (x.2 (D.circleOf x.1 (D.edgeOf (c, 0)))) (x.2 (D.circleOf x.1 (D.edgeOf (c, 2))))
                (y.2 (D.circleOf y.1 (D.edgeOf (c, 0)))))
        else 0 := by
  obtain ⟨η, hη, key⟩ := exists_sign_conjugation (K := K)
    (G := EnhancedState D) (fun x => x.state) e
    (fun c x y hne => by
      by_contra hc
      rw [he, if_neg (fun h0 => hc ⟨h0.1, h0.2.1⟩)] at hne
      exact hne rfl)
    σ (fun s c => edgeSign s c) (sign_mul_self_of_isSignAssignment hσ)
    (fun s c => CubeRelabel.edgeSign_mul_self s c) hσ.2
    (fun s c c' hne hc hc' => CubeCommutes.edgeSign_antisymm s hne hc hc')
  refine ⟨fun x => η ((EnhancedState.equivSigma D).symm x), fun x => hη _, fun x y => ?_⟩
  rw [key, edgeSum_eq_abstract h m Δ e he]
  rfl

end RankTwo

end KhovanovB
