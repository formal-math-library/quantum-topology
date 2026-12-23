/-
The operator of a connection as one of the operators of its constant path.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SwitchTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryTerms

/-!
# Constant paths of connections

The operator of a connection is the linearised equation of its constant path late and complex linear
early.  Its term of order zero slides along the path, and it depends on the time of the switch
alone.

## Main results

* `FurtherProofs.InstantonKnot.exists_isSlidingTerm_const`: constant terms which are switched.
* `FurtherProofs.InstantonKnot.Official.switchedOperator_zero_zero`: the operator of a connection.
-/

open Module Set UniformSpace InstantonWeb
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- Terms that depend on the first time alone have extensions which do so. -/
private theorem apply_eq_of_isSlidingTerm {k : EReal → End ℝ S}
    {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)}
    (h : IsSlidingTerm hT (fun p _ => k p) B) (p q q' : EReal) : B (p, q) = B (p, q') := by
  have h1 (q : EReal) (v : S) : B (p, q) v = (k p v : S) := by
    simpa [diagonal_apply] using (h.isOrderZero p q).apply_coe 0 v
  exact ContinuousLinearMap.ext fun x => Completion.denseRange_coe.induction_on x
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
      fun v => (h1 q v).trans (h1 q' v).symm

/-- **The linearised equation of a constant path** which is switched to a complex linear one. -/
theorem exists_isSlidingTerm_const {Q J : End ℝ S} (hQ : IsBoundedTerm hT Q) (hs : Q.IsSymmetric)
    (hJ : IsBoundedTerm hT J) (hJs : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hR : IsBoundedTerm hT (T - complexPart J T)) :
    ∃ K : C(EReal × EReal, Completion S →L[ℝ] Completion S),
      IsSlidingTerm hT (fun p _ => switchedTerm T Q J (switchTime p)) K ∧
        (∀ p q (v : S), (K (p, q)).adjoint v = switchedTerm T Q (-J) (switchTime p) v) ∧
          ∀ p q q', K (p, q) = K (p, q') := by
  have h1 : ∃ B : ℝ →ᵇ Completion S →L[ℝ] Completion S, IsOrderZero hT (fun _ => Q) B := by
    simpa using exists_isOrderZero_sum (fun _ : Unit => hQ) (c := fun _ _ => 1) fun _ j =>
      isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j
  have h := exists_isSlidingTerm_switchedTerm (hT := hT) (Q := fun _ => Q)
    (b := .const _ hQ.extension) (fun _ v => hQ.extension_coe v) h1 hQ hQ hJ hR isSwitch_switchTime
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2 (fun _ => hs) hJs,
    apply_eq_of_isSlidingTerm h.choose_spec.1⟩

namespace Official

/-- The operator of a connection is that of its constant path at the time `0`. -/
theorem switchedOperator_zero_zero {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A}
    {P : BifoldBundle A} {w : Set M} (ξ : InstantonFloer.Admissible.UnitField g)
    (π : InstantonWeb.Perturbation A univ w) (L : SpinLift P (univ \ (S ∪ w)))
    {α : FrameOneForm A} : switchedOperator ξ π L (fun _ => α) 0 0 =
      InstantonFloer.Admissible.endOperator ξ π L α := by
  have h := switchedOperator_coe ξ π L (fun _ => α) 0 0
  rw [EReal.coe_zero] at h
  simp only [add_zero] at h
  exact h

end Official

end FurtherProofs.InstantonKnot
