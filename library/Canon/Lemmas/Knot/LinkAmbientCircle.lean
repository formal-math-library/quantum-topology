/-
Ambient isotopy of oriented links with one component, and of oriented knots.
-/
import Canon.Knot.TameLink
import Canon.Knot.OrientedAmbient
import Canon.Lemmas.Topology.CircleOrderIso

/-!
# Oriented links with one component and oriented knots

A closed curve of period `2π` in a space is a map of the unit circle read through `Circle.exp`.
For two such curves, ambient isotopy of oriented links with one component
(`Knot.OrientedLinkAmbientIsotopic`) is ambient isotopy of oriented knots
(`Knot.OrientedAmbientIsotopic`): an increasing bijection of the line that commutes with the
translation by `2π` is the same as a homeomorphism of the circle homotopic to the identity.

## Main results

* `Knot.orientedLinkAmbientIsotopic_circle_iff`: the two relations agree on knots parametrised
  by the unit circle.
-/

namespace Knot

variable {M : Type*} [TopologicalSpace M]

/-- For two maps `γ`, `γ'` of the unit circle to a space, the closed curves `t ↦ γ (exp (i t))`
and `t ↦ γ' (exp (i t))`, as oriented links with one component, are ambient isotopic exactly when
`γ` and `γ'` are ambient isotopic as oriented knots. -/
theorem orientedLinkAmbientIsotopic_circle_iff {γ γ' : Circle → M} :
    OrientedLinkAmbientIsotopic (fun (_ : Fin 1) (t : ℝ) => γ (Circle.exp t))
      (fun (_ : Fin 1) (t : ℝ) => γ' (Circle.exp t)) ↔ OrientedAmbientIsotopic γ γ' := by
  constructor
  · rintro ⟨g, σ, θ, hg, hθ, h⟩
    refine ⟨g, Circle.homeomorphOfOrderIso (θ 0) (hθ 0), hg,
      Circle.homotopic_homeomorphOfOrderIso _ _, fun z => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [Circle.homeomorphOfOrderIso_exp]
    exact h 0 t
  · rintro ⟨g, s, hg, hs, h⟩
    obtain ⟨θ, hθ, hsθ⟩ := Circle.exists_orderIso_of_homotopic_id s hs
    exact ⟨g, 1, fun _ => θ, hg, fun _ => hθ, fun _ t => (h _).trans (congrArg γ' (hsθ t))⟩

end Knot
