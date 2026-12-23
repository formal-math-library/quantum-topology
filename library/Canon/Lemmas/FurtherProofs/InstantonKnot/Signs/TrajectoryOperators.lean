/-
The linearised equation along a trajectory as an operator with slice terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DeformedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlidingHessians
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Operator

/-!
# The linearised equation along a trajectory

The linearised equation at a trajectory on a cylinder is an operator whose terms of order zero are
those of the perturbed Hessians along the trajectory.  If these are moved towards complex linear
ones, then the operators after a weight are those with terms which depend on two times.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.operator_eq_line`: the linearised equation.
* `FurtherProofs.InstantonKnot.SliceDatum.evolution_eq`: the operators after a weight.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Quaternion
open Manifold Module
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- The extensions of terms which slide. -/
private theorem IsSlidingTerm.apply_coe {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {P : End ℝ S} {hP : SolvableOperator (-P)} {Q : EReal → End ℝ S} {J : End ℝ S} {θ : EReal → ℝ}
    {K : C(EReal × EReal, UniformSpace.Completion S →L[ℝ] UniformSpace.Completion S)}
    (hK : IsSlidingTerm hP (fun p q => switchedTerm (-P) (Q q - P) J (θ p)) K) (p q : EReal)
    (u : S) : K (p, q) u = (switchedTerm (-P) (Q q + -P) J (θ p) u : S) := by
  simpa [diagonal_apply, ← sub_eq_add_neg] using (hK.isOrderZero p q).apply_coe 0 u

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}
  {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : N.term.IsTrajectory X Y a)

include h

/-- **The linearised equation along a trajectory** has the terms of the Hessians. -/
theorem operator_eq_line (hE : finrank ℝ E = 3) {c : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t : ℝ, IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds t)) 0 0 (c t)) :
    N.operator (pathForm a) = N.line c := by
  have hA := isField_pathForm hE h
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded
    N.frame.exists_isSobolevPiece_cylinder.choose_spec
  refine (operator_eq hA hC).trans (ContinuousLinearMap.ext fun K => (toPairs N.frame).injective
    ((SliceTerm.toPairs_sliceDeriv h.isFlowLine.isConnectionPath hA.1 (fun _ => rfl) (fun _ => rfl)
      hA.2 hC (h0 := N.bundle.isConnection_zero.1) (fun t u => (hc t u).trans ?_) K).trans
        (toPairs_line c K).symm))
  simp only [UnitForm.deform, zero_smul, add_zero, sub_zero, QuaternionBundle.hessian_eq_operator]
  rfl

variable {hA : SolvableOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)}
  {K : C(EReal × EReal, N.ZeroTerm)}
  (hK : IsSlidingTerm hA (h.switchedHessian (-v.sections) switchTime) K)

include hK

/-- The terms for two times after a weight. -/
theorem isDeformedTerm_of_isSlidingTerm (δ : ℝ) (p q : EReal) :
    IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds q)) (switchTime p) δ
      (K (p, q) - δ • .id ℝ _) :=
  isDeformedTerm_sub_smul (T := -N.bundle.hessian N.bundle.isConnection_zero.1)
    (fun u => by rw [QuaternionBundle.hessian_eq_operator]; rfl) (hK.apply_coe p q)

/-- **The operators along a trajectory** after a weight. -/
theorem evolution_eq {δ : ℝ} {s : ℝ → ℝ} {p q : EReal} (hs : ∀ t : ℝ, switchTime (t + p) = s t)
    {Z : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (e : ∀ t : ℝ, withEnds X Y a (t + q) = Z t)
    {hZ : ∀ t, N.bundle.IsConnection (Z t)} {c : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, IsDeformedTerm v (N.term.hessian (hZ t)) (s t) δ (c t)) :
    N.bundle.imaginaryPairs.evolution pairSymbol c = slidingOperator pairSymbol K δ p q := by
  obtain rfl : (fun t : ℝ => switchTime (t + p)) = s := funext hs
  obtain rfl : (fun t : ℝ => withEnds X Y a (t + q)) = Z := funext e
  exact evolution_eq_slidingOperator fun t =>
    (hc t).eq (isDeformedTerm_of_isSlidingTerm h hK δ (t + p) (t + q))

end SliceDatum

end FurtherProofs.InstantonKnot
