/-
The rank two Frobenius complex of a planar diagram code squares to zero.
-/
import Canon.Lemmas.Khovanov.RankTwoSquareRing
import Canon.Lemmas.Khovanov.IncidenceBridge

/-!
# The rank two cube of a planar diagram

For a planar diagram code the incidence matrix on enhanced states, written edge by edge as in
`KhovanovB.edgeIncidence` but with structure constants in a commutative ring, is the incidence
matrix of the abstract cube on the arcs of the diagram.  For the structure constants of
`X² = h X + t` it squares to zero.

## Main results

* `KhovanovB.RankTwo.edgeSum_eq_abstract`: the two forms of the incidence matrix agree.
* `KhovanovB.RankTwo.sum_edgeSum_mul_eq_zero`: the square is zero.
-/

namespace KhovanovB

namespace RankTwo

open Diagram

variable {K : Type*} [CommRing K] {D : PD}

/-- On a planar diagram the sum of the signed edge maps is the incidence matrix of the abstract
cube of resolutions on the arcs, for structure constants in any commutative ring. -/
theorem edgeSum_eq_abstract (h : D.IsPlanar) (m Δ : Bool → Bool → Bool → K)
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
    (x y : EnhancedState D) :
    ∑ c, (edgeSign x.state c : K) * e c x y =
      ∑ c : D.Crossing,
        if x.state c = false ∧ y.state = Function.update x.state c true ∧
            ∀ z : D.Edge, D.circleOf x.state z ≠ D.circleOf x.state (D.edgeOf (c, 0)) →
              D.circleOf x.state z ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
              y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z) then
          (CubeCommutes.edgeSign x.state c : K) *
            (if D.circleOf x.state (D.edgeOf (c, 0)) = D.circleOf x.state (D.edgeOf (c, 2)) then
              Δ (x.label (D.circleOf x.state (D.edgeOf (c, 0))))
                (y.label (D.circleOf y.state (D.edgeOf (c, 0))))
                (y.label (D.circleOf y.state (D.edgeOf (c, 2))))
            else
              m (x.label (D.circleOf x.state (D.edgeOf (c, 0))))
                (x.label (D.circleOf x.state (D.edgeOf (c, 2))))
                (y.label (D.circleOf y.state (D.edgeOf (c, 0)))))
        else 0 := by
  obtain ⟨sx, lx⟩ := x
  obtain ⟨sy, ly⟩ := y
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [he]
  by_cases H : sx c = false ∧ sy = Function.update sx c true ∧
      ∀ z : D.Edge, D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 0)) →
        D.circleOf sx z ≠ D.circleOf sx (D.edgeOf (c, 2)) →
        ly (D.circleOf sy z) = lx (D.circleOf sx z)
  · rw [if_pos H, if_pos ⟨H.1, H.2.1, (label_condition_iff c sx sy lx ly).2 H.2.2⟩]
    obtain ⟨hc, hy, -⟩ := H
    change sy = _ at hy
    subst hy
    refine congrArg₂ _ rfl ?_
    rcases h.circleOf_merge_or_split sx c hc with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
    · rw [if_neg k1, if_pos ⟨k1, k2⟩]
      rfl
    · rw [if_pos k1, if_neg (fun h' => h'.1 k1), if_pos ⟨k1, k2⟩]
      rfl
  · rw [if_neg H, if_neg, mul_zero]
    rintro ⟨h1, h2, h3, h4⟩
    exact H ⟨h1, h2, (label_condition_iff c sx sy lx ly).1 ⟨h3, h4⟩⟩

/-- **The rank two complex of a planar diagram is a complex**: for the structure constants of
`X² = h X + t`, `Δ 1 = 1 ⊗ X + X ⊗ 1 - h 1 ⊗ 1`, `Δ X = X ⊗ X + t 1 ⊗ 1` in any commutative
ring, the matrix of the signed sum of the edge maps squares to zero. -/
theorem sum_edgeSum_mul_eq_zero (h : D.IsPlanar) (a b : K) (m Δ : Bool → Bool → Bool → K)
    (hm : ∀ u v w, m u v w = if u && v then (if w then a else b)
      else if w = (u || v) then 1 else 0)
    (hΔ : ∀ u v w, Δ u v w = if u then (if v && w then 1 else if !v && !w then b else 0)
      else if v != w then 1 else if !v && !w then -a else 0)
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
    (x z : EnhancedState D) :
    ∑ y, (∑ c, (edgeSign x.state c : K) * e c x y) *
      (∑ c, (edgeSign y.state c : K) * e c y z) = 0 := by
  simp only [edgeSum_eq_abstract h m Δ e he]
  have := sum_incidence_mul_eq_zero D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall _ _ _ fun s c hs => h.circleOf_merge_or_split s c hs)
    a b m Δ hm hΔ _ (fun _ _ => rfl) (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D z)
  rw [← Equiv.sum_comp (EnhancedState.equivSigma D)] at this
  exact this

end RankTwo

end KhovanovB
