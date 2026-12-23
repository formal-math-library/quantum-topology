/-
The number of components of the third link of a skein triple.
-/
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.SkeinTriple.LinkSkein
import Canon.Lemmas.LinkPoly.SmoothingComponents

/-!
# The number of components of the third link of a skein triple

The smoothing of a crossing that respects the orientation splits a component in two when both
strands of the crossing belong to it, and joins two components into one when the strands belong
to different components.  So the link `L₀` of a skein triple `(L₊, L₋, L₀)` has one component
more or one component less than `L₊`.

## Main results

* `LinkPoly.Descent.numComponents_resolve_orientedState_of_componentOf_ne`: the oriented
  smoothing of a crossing between two components of a diagram has one component less.
* `Diagram.PD.IsSkeinTriple.numComponents_smoothing`: the count for a skein triple of diagrams.
* `Knot.IsSkeinTriple.numComponents_smoothing`: the count for a skein triple of links in a ball
  of the 3-sphere.
-/

open scoped Manifold

namespace LinkPoly

namespace Descent

open Diagram PD Equiv

variable {D : PD}

/-- **The smoothing of a crossing between two components that respects an orientation.**  If the
two strands through the crossing `c` belong to different components, the smoothing of `c` that
respects an orientation of the diagram joins these two components into one. -/
theorem numComponents_resolve_orientedState_of_componentOf_ne (o : D.Orientation)
    {c : D.Crossing} (h : D.componentOf (c, 0) ≠ D.componentOf (c, 1)) :
    (D.resolve c (D.orientedState o c)).numComponentsB + 1 = D.numComponentsB := by
  obtain ⟨p, q, hp, hq, hpq, hpo, hqo, hp0, hq1⟩ := exists_out_eq_false o c
  have hS := smooth_orientedState_eq_opp o c hp hq hpq (hqo.trans hpo.symm)
  rw [← hp0, ← hq1, Ne, componentOf_eq_iff_sameCycle_nextPass, not_or] at h
  obtain ⟨hn1, hn2⟩ := h
  -- the two transpositions of the smoothing each join two cycles of the passage
  have h5 := numCycles_nextPass_resolve_add_eq D c (D.orientedState o c) hp
  rw [hS, D.opp_opp] at h5
  have h1 := numCycles_mul_swap_of_not_sameCycle (nextPass D) hn1
  have hn3 : ¬ (nextPass D * swap p q).SameCycle (D.opp p) (D.opp q) := by
    intro h3
    have h4 : (nextPass D).SameCycle (D.opp p) (D.opp q) := by
      refine sameCycle_of_agree (fun u => (nextPass D).SameCycle (D.opp p) u)
        (fun u hu => ?_) (fun u hu => ?_) (Perm.SameCycle.refl _ _) h3
      · have e : (nextPass D * swap p q) u = nextPass D u := by
          rw [Perm.mul_apply, swap_apply_of_ne_of_ne]
          · rintro rfl
            exact not_sameCycle_opp D u hu.symm
          · rintro rfl
            have := sameCycle_opp hu
            rw [D.opp_opp] at this
            exact hn2 this
        rw [e]
        exact Perm.sameCycle_apply_right.mpr hu
      · rw [Perm.mul_apply, swap_apply_of_ne_of_ne]
        · rintro rfl
          exact not_sameCycle_opp D u hu.symm
        · rintro rfl
          have := sameCycle_opp hu
          rw [D.opp_opp] at this
          exact hn2 this
    have h6 := sameCycle_opp h4
    rw [D.opp_opp, D.opp_opp] at h6
    exact hn1 h6
  have h2 := numCycles_mul_swap_of_not_sameCycle (nextPass D * swap p q) hn3
  have c1 : ∀ E : PD, numCycles (E.oppPerm * E.edgePerm) = numCycles (nextPass E) := fun E =>
    numCycles_mul_comm _ _
  show numCycles ((D.resolve c (D.orientedState o c)).oppPerm *
      (D.resolve c (D.orientedState o c)).edgePerm) / 2 +
    (D.loops + D.resolveLoops c (D.orientedState o c)) + 1 =
      numCycles (D.oppPerm * D.edgePerm) / 2 + D.loops
  rw [c1, c1]
  omega

end Descent

end LinkPoly

namespace Diagram

namespace PD

/-- **The third diagram of a skein triple has one component more or one component less than the
first**: the smoothing that respects the orientation splits a component or joins two. -/
theorem IsSkeinTriple.numComponents_smoothing {P M Z : Σ D : PD, D.Orientation}
    (h : IsSkeinTriple P M Z) :
    Z.1.numComponentsB = P.1.numComponentsB + 1 ∨ Z.1.numComponentsB + 1 = P.1.numComponentsB := by
  obtain ⟨c, -, -, o', -, rfl⟩ := h
  by_cases hc : P.1.componentOf (c, 0) = P.1.componentOf (c, 1)
  · exact Or.inl (LinkPoly.Descent.numComponents_resolve_orientedState_of_componentOf_eq P.2 hc)
  · exact Or.inr (LinkPoly.Descent.numComponents_resolve_orientedState_of_componentOf_ne P.2 hc)

end PD

end Diagram

namespace Knot

/-- **The link `L₀` of a skein triple in a ball of the 3-sphere has one component more or one
component less than the links `L₊` and `L₋`.** -/
theorem IsSkeinTriple.numComponents_smoothing {n m : ℕ}
    {Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) : m = n + 1 ∨ n = m + 1 := by
  obtain ⟨P, M, Z, hT, h1, -, h3⟩ := h.isLinkSkeinTriple
  have e1 := h1.numComponents_eq
  have e3 := h3.numComponents_eq
  rcases hT.numComponents_smoothing with h | h <;> omega

end Knot
