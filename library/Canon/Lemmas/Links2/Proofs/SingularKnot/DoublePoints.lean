import Canon.Bridge.Proofs.Knot.VassilievOrder

/-!
# The number of double points of a singular knot

A singular knot of period one with `k` double points is the same as an official singular link with
one component and `k` double points in `ℝ³`, up to the change of parameter `t ↦ 2πt`.

## Main results

* `Published2.Links.SingularKnot.numDoublePoints_eq_iff`: the number of double points of a singular
  knot is the number of double points of the official singular links with the same curve.
* `Published2.Links.SingularKnot.exists_singularKnot`: every official singular link with one
  component is the curve of a singular knot.
-/

open scoped Manifold ContDiff
open Real

namespace Published2.Links.SingularKnot

/-- Every official singular link with one component in `ℝ³` is, up to the change of parameter
`t ↦ 2πt`, a singular knot, which has the same number of double points. -/
theorem exists_singularKnot {k : ℕ}
    (K : Knot.SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ S : Canon.SingularKnot, (∀ t, S.toFun t = K.toFun 0 (2 * π * t)) ∧ S.numDoublePoints = k := by
  obtain ⟨br, hbr⟩ := K.exists_marking
  let L : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k := ⟨K, br, hbr⟩
  exact ⟨L.toPeriodOneSingularKnot, fun _ ↦ rfl, L.numDoublePoints_toPeriodOne⟩

/-- A singular knot has `k` double points exactly when its curve is, up to the change of parameter
`t ↦ 2πt`, an official singular link with one component and `k` double points. -/
theorem numDoublePoints_eq_iff (S : Canon.SingularKnot) (k : ℕ) :
    S.numDoublePoints = k ↔ ∃ K : Knot.SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k,
      ∀ t, S.toFun t = K.toFun 0 (2 * π * t) := by
  constructor
  · rintro rfl
    obtain ⟨k, K, rfl⟩ := Knot.MarkedSingularLink.exists_toPeriodOneSingularKnot_eq S
    rw [K.numDoublePoints_toPeriodOne]
    exact ⟨K.1, fun _ ↦ rfl⟩
  · rintro ⟨K, hK⟩
    obtain ⟨T, hT, rfl⟩ := exists_singularKnot K
    obtain ⟨f, _, _, _, _, _, _⟩ := S
    obtain ⟨g, _, _, _, _, _, _⟩ := T
    obtain rfl : f = g := funext fun t ↦ (hK t).trans (hT t).symm
    rfl

end Published2.Links.SingularKnot
