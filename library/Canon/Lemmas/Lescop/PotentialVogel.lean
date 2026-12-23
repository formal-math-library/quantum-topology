/-
The potential polynomial under a step of Vogel's algorithm.
-/
import Canon.Lemmas.Diagram.Vogel.Basic
import Canon.Lemmas.Lescop.BigonComponents
import Canon.Lemmas.Lescop.PotentialTransport

/-!
# The potential polynomial and Vogel's algorithm

When a strand is pushed across another one, the components of the diagram correspond to those of
the new diagram, and a potential polynomial of the new diagram gives one of the old diagram with
the same mixed derivative.  In particular this holds for each step of Vogel's algorithm.

## Main results

* `Lescop.exists_isPotentialPolynomial_of_insertBigon`
* `Lescop.exists_isPotentialPolynomial_of_isVogelStep`
-/

noncomputable section

namespace Lescop

open Diagram Diagram.PD LinkPoly

variable {D : PD} {x y : D.Dart} (ov : Bool) (hxy : x ≠ y)
  (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y))

/-- Undoing a second Reidemeister move that pushes the strand of `x` across that of `y`, the
two running in opposite directions seen from these darts, keeps the existence and the mixed
derivative of the potential polynomial. -/
theorem exists_isPotentialPolynomial_of_insertBigon (hne : x ≠ D.edge y)
    (hsame : SameFace D x (D.edge y)) (o : D.Orientation) (hout : o.out y = !o.out x)
    {P : AddMonoidAlgebra ℤ ((D.insertBigon x y ov hxy hface).Component → ℤ)}
    (hP : IsPotentialPolynomial (D.insertBigon x y ov hxy hface)
      (D.insertBigonOrientation x y ov hxy hface o) P) :
    ∃ Q, IsPotentialPolynomial D o Q ∧ mixedDerivative Q = mixedDerivative P := by
  let ψ := Equiv.ofBijective _ (bigonComponentMap_bijective ov hxy hface)
  refine exists_isPotentialPolynomial_of_componentEquiv ψ (fun b => ?_) hP
  rcases b with b | k
  · refine ⟨Sum.inl (liftDart (liftDart b)), rfl, ?_⟩
    obtain ⟨hq0, hp1, hq1, hp0⟩ := componentOf_bigon ov hxy hface
    have hx : ∀ d, ψ.symm ((D.insertBigon x y ov hxy hface).componentOf
        (liftDart (liftDart d))) = D.componentOf d := fun d =>
      ψ.symm_apply_apply (D.componentOf d)
    refine potentialSum_insertBigon ov hne hsame hxy hface o hout _ _
      (fun d => congrArg (componentVariable D) (hx d)) ?_ ?_ ?_ ?_ b <;>
      refine congrArg (componentVariable D) ?_
    · rw [hq0, hx]
    · rw [hp1, hx]
    · rw [hq1, hx]
    · rw [hp0, hx]
  · refine ⟨Sum.inr k, rfl, ?_⟩
    have hD : D.numCrossings ≠ 0 := fun h => (Fin.cast h x.1).elim0
    simp [potentialSum, hD]

/-- A step of Vogel's algorithm keeps the existence and the mixed derivative of the potential
polynomial. -/
theorem exists_isPotentialPolynomial_of_isVogelStep {X Y : Σ D : PD, D.Orientation}
    (h : IsVogelStep X Y) {P : AddMonoidAlgebra ℤ (Y.1.Component → ℤ)}
    (hP : IsPotentialPolynomial Y.1 Y.2 P) :
    ∃ Q, IsPotentialPolynomial X.1 X.2 Q ∧ mixedDerivative Q = mixedDerivative P := by
  obtain ⟨D, o⟩ := X
  obtain ⟨x, e, ov, hd, rfl⟩ := h
  refine exists_isPotentialPolynomial_of_insertBigon ov hd.ne_edge hd.face_eq ?_ ?_ o ?_ hP
  · rw [D.edge_edge]
    exact fun h => hd.2.2 (h ▸ Equiv.Perm.SameCycle.refl _ _)
  · rw [D.edge_edge]
    exact hd.1
  · rw [o.out_edge, hd.2.1]

end Lescop

end
