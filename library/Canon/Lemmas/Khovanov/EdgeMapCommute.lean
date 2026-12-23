/-
The maps of the edges of the Khovanov cube of a planar diagram commute.
-/
import Canon.Lemmas.Khovanov.EdgeMap

/-!
# The edge maps of a planar diagram commute

The square faces of the cube of smoothings of a planar diagram commute when the maps of the
edges are taken without signs: the edge maps at two crossings commute.

* `KhovanovB.edgeIncidence_eq_edgeEntry`: for a planar diagram the matrix of the edges that change
  a crossing is the matrix of the edges of the abstract cube of
  `Canon.Lemmas.Khovanov.CubeCommutes`.
* `KhovanovB.sum_edgeIncidence_mul_comm`: the matrices of the edges at two crossings commute.
* `KhovanovB.edgeMap_comp_comm`: the edge maps at two crossings commute.
-/

namespace KhovanovB

open Diagram

/-- For a planar diagram the matrix of the edges that change the crossing `c` is the matrix of
the edges of the abstract cube of resolutions. -/
theorem edgeIncidence_eq_edgeEntry {D : PD} (h : D.IsPlanar) (c : D.Crossing)
    (x y : EnhancedState D) :
    edgeIncidence mulCoeff comulCoeff D c x y =
      CubeCommutes.edgeEntry D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        CubeCommutes.mulCoeff CubeCommutes.comulCoeff c (EnhancedState.equivSigma D x)
        (EnhancedState.equivSigma D y) := by
  unfold edgeIncidence CubeCommutes.edgeEntry CubeCommutes.edgeCoeff
  show _ = if x.state c = false ∧ y.state = Function.update x.state c true then
      (if ∀ z : D.Edge, D.circleOf x.state z ≠ D.dartCircle x.state (c, 0) →
          D.circleOf x.state z ≠ D.dartCircle x.state (c, 2) →
          y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z) then
        (if D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) then
          CubeCommutes.comulCoeff (x.label (D.dartCircle x.state (c, 0)))
            (y.label (D.dartCircle y.state (c, 0))) (y.label (D.dartCircle y.state (c, 2)))
        else
          CubeCommutes.mulCoeff (x.label (D.dartCircle x.state (c, 0)))
            (x.label (D.dartCircle x.state (c, 2))) (y.label (D.dartCircle y.state (c, 0))))
      else 0)
    else 0
  have hloop : (∀ l : Fin D.loops, D.loopCircle x.state l ≠ D.dartCircle x.state (c, 0) →
      D.loopCircle x.state l ≠ D.dartCircle x.state (c, 2) →
      y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)) ↔
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) := by
    constructor
    · intro h1 l
      exact h1 l (D.dartCircle_ne_loopCircle x.state _ l).symm
        (D.dartCircle_ne_loopCircle x.state _ l).symm
    · intro h1 l _ _
      exact h1 l
  by_cases hcond : x.state c = false ∧ y.state = Function.update x.state c true ∧
      (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
        D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
        y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)
  · have hedge : ∀ z : D.Edge, D.circleOf x.state z ≠ D.dartCircle x.state (c, 0) →
        D.circleOf x.state z ≠ D.dartCircle x.state (c, 2) →
        y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z) :=
      (forall_edge_label_iff x y _ _).2 ⟨hcond.2.2.1, hloop.2 hcond.2.2.2⟩
    have hst : x.state c = false ∧ y.state = Function.update x.state c true :=
      ⟨hcond.1, hcond.2.1⟩
    rw [if_pos hcond, if_pos hst, if_pos hedge]
    have hms := h.circleOf_merge_or_split x.state c hcond.1
    rw [← hcond.2.1] at hms
    rcases hms with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · have h1' : D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) := h1
      have hm : D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) := ⟨h1, h2⟩
      rw [if_pos hm, if_neg h1', mulCoeff_eq_cube]
    · have h1' : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) := h1
      have hm : ¬ (D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2)) := fun hh => hh.1 h1
      have hs : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) := ⟨h1, h2⟩
      rw [if_neg hm, if_pos hs, if_pos h1', comulCoeff_eq_cube]
  · rw [if_neg hcond]
    by_cases h1 : x.state c = false ∧ y.state = Function.update x.state c true
    · have h2 : ¬ ∀ z : D.Edge, D.circleOf x.state z ≠ D.dartCircle x.state (c, 0) →
          D.circleOf x.state z ≠ D.dartCircle x.state (c, 2) →
          y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z) := by
        intro h3
        have h4 := (forall_edge_label_iff x y _ _).1 h3
        exact hcond ⟨h1.1, h1.2, h4.1, hloop.1 h4.2⟩
      rw [if_pos h1, if_neg h2]
    · rw [if_neg h1]

/-- For a planar diagram the matrices of the edges at two different crossings commute: the square
faces of the cube commute when the maps of the edges are taken without signs. -/
theorem sum_edgeIncidence_mul_comm {D : PD} (h : D.IsPlanar) {c c' : D.Crossing} (hne : c ≠ c')
    (x z : EnhancedState D) :
    ∑ y, edgeIncidence mulCoeff comulCoeff D c x y * edgeIncidence mulCoeff comulCoeff D c' y z =
      ∑ y, edgeIncidence mulCoeff comulCoeff D c' x y *
        edgeIncidence mulCoeff comulCoeff D c y z := by
  have key := CubeCommutes.sum_edgeEntry_mul_edgeEntry_comm D.circleOf
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun s c hs => h.circleOf_merge_or_split s c hs)) hne
    (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D z)
  refine Eq.trans (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun y => ?_)
    (key.trans (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun y => ?_).symm)
  · rw [edgeIncidence_eq_edgeEntry h, edgeIncidence_eq_edgeEntry h]
  · rw [edgeIncidence_eq_edgeEntry h, edgeIncidence_eq_edgeEntry h]

universe u

/-- For a planar diagram the edge maps at two crossings commute. -/
theorem edgeMap_comp_comm (R : Type u) [CommRing R] {D : PD} (h : D.IsPlanar)
    (c c' : D.Crossing) :
    edgeMap R D c' ∘ₗ edgeMap R D c = edgeMap R D c ∘ₗ edgeMap R D c' := by
  by_cases hne : c = c'
  · rw [hne]
  refine LinearMap.ext fun f => funext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, edgeMap_apply, edgeMap_apply]
  simp only [edgeMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y x => f x * (edgeIncidence mulCoeff comulCoeff D c' x y : R) *
      (edgeIncidence mulCoeff comulCoeff D c y z : R))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := congrArg (Int.cast : ℤ → R) (sum_edgeIncidence_mul_comm h hne x z)
  simp only [Int.cast_sum, Int.cast_mul] at h1
  simp only [mul_assoc, ← Finset.mul_sum, h1]

end KhovanovB
