import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Circles
import Canon.Published3.Knot.LinkMap

/-!
# A link as one map of circles

The proofs use links in space whose components have period one, and the map `Canon.Link.circleMap`
of the disjoint union of the circles `ℝ / ℤ`, one for every component, into space.  Official links
have components of period `2π`.  After the change of parameter `t ↦ 2π t` the map of the proofs is
the official `Published3.linkMap`.
-/

noncomputable section

open Real

namespace Published3.Links

/-- The change of parameter of the circles of a link, from period one to period `2π`. -/
def circleScale (n : ℕ) : Fin n × AddCircle (1 : ℝ) ≃ₜ Fin n × AddCircle (2 * π) :=
  (Homeomorph.refl _).prodCongr
    (AddCircle.homeomorphAddCircle 1 (2 * π) one_ne_zero two_pi_pos.ne')

/-- **The map of a link**, for official links. -/
theorem circleMap_toPeriodOne {n : ℕ}
    (L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin n × AddCircle (1 : ℝ)) : L.toPeriodOne.circleMap p = linkMap L (circleScale n p) := by
  obtain ⟨i, x⟩ := p
  induction x using QuotientAddGroup.induction_on with | H t => ?_
  change L i (2 * π * t) = L i (t * (1⁻¹ * (2 * π)))
  rw [inv_one, one_mul, mul_comm]

/-- **The map of a link**, for the links of the proofs. -/
theorem circleMap_eq_linkMap (M : Canon.Link) (p : Fin M.numComponents × AddCircle (1 : ℝ)) :
    M.circleMap p = linkMap (Knot.Link.ofPeriodOne M (Equiv.refl _)) (circleScale _ p) := by
  obtain ⟨i, x⟩ := p
  induction x using QuotientAddGroup.induction_on with | H t => ?_
  change M.curve i t = M.curve i ((2 * π)⁻¹ * (t * (1⁻¹ * (2 * π))))
  rw [inv_one, one_mul, mul_comm t, inv_mul_cancel_left₀ two_pi_pos.ne']

end Published3.Links
