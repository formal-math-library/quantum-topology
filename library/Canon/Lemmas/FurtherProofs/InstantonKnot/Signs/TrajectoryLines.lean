/-
The equations along a trajectory tend to those at its limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DeformedTerms

/-!
# Lines of trajectories

Along a trajectory of a Floer slice the terms of the linearised equations, moved towards complex
linear ones, depend continuously on the time, and tend to those at the limits of the trajectory.  So
these equations are operators over the cylinder with given limits.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.line_mem_lines`: the limits.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion
open Set Filter Manifold MeasureTheory Module UniformSpace
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- The terms of switched operators. -/
private theorem switched_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {P : End ℝ S} {hP : SolvableOperator (-P)} {Q : EReal → End ℝ S} {J : End ℝ S} {θ : EReal → ℝ}
    {K : C(EReal × EReal, Completion S →L[ℝ] Completion S)}
    (hK : IsSlidingTerm hP (fun p q => switchedTerm (-P) (Q q - P) J (θ p)) K) (p q : EReal)
    (u : S) : K (p, q) u = (switchedTerm (-P) (Q q + -P) J (θ p) u : S) := by
  simpa [diagonal_apply, ← sub_eq_add_neg] using (hK.isOrderZero p q).apply_coe 0 u

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}
  {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

private theorem line_mem_lines (h : N.term.IsTrajectory X Y a)
    {hA : SolvableOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)}
    {K : C(EReal × EReal, N.ZeroTerm)}
    (hK : IsSlidingTerm hA (h.switchedHessian (-v.sections) switchTime) K) {p : EReal} {δ : ℝ}
    {c : ℝ →ᵇ N.ZeroTerm} (hc : ∀ t : ℝ, IsDeformedTerm v (N.term.hessian
      (h.isConnection_withEnds t)) (switchTime p) δ (c t)) {β₀ β₁ : N.ZeroTerm}
    (h₀ : IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds ⊤)) (switchTime p) δ β₀)
    (h₁ : IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds ⊥)) (switchTime p) δ β₁) :
    N.line c ∈ N.lines (-1) β₀ β₁ := by
  have h2 (q : EReal) : IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds q)) (switchTime p)
      δ (K (p, q) - δ • .id ℝ _) := isDeformedTerm_sub_smul
    (T := -N.bundle.hessian N.bundle.isConnection_zero.1)
    (fun u => by rw [QuaternionBundle.hessian_eq_operator]; rfl) (switched_apply hK p q)
  have h3 : Continuous fun q : EReal => K (p, q) - δ • .id ℝ _ :=
    (K.continuous.comp (Continuous.prodMk_right p)).sub continuous_const
  refine ⟨c, ?_, ?_, rfl⟩
  · rw [h₀.eq (h2 ⊤)]
    exact ((h3.tendsto ⊤).comp (EReal.tendsto_coe_atTop.comp
      (tendsto_id.const_mul_atBot_of_neg neg_one_lt_zero))).congr fun t => (h2 _).eq (hc _)
  · rw [h₁.eq (h2 ⊥)]
    exact ((h3.tendsto ⊥).comp (EReal.tendsto_coe_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg neg_one_lt_zero))).congr fun t => (h2 _).eq (hc _)

end SliceDatum

open SliceDatum

/-- **The equations along a trajectory**, linearised or complex linear, tend to those at its
limits. -/
theorem FloerSlice.line_mem_lines {N : FloerSlice} {X Y : {B // N.datum.term.IsCritical B}}
    {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X.1 Y.1 a)
    {p : EReal} {δ : ℝ} {c : ℝ →ᵇ N.datum.ZeroTerm} (hc : ∀ t : ℝ, IsDeformedTerm N.unitForm
      (N.datum.term.hessian (h.isConnection_withEnds t)) (switchTime p) δ (c t))
    {β₀ β₁ : N.datum.ZeroTerm}
    (h₀ : IsDeformedTerm N.unitForm (N.datum.term.hessian Y.2.1) (switchTime p) δ β₀)
    (h₁ : IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) (switchTime p) δ β₁) :
    N.datum.line c ∈ N.datum.lines (-1) β₀ β₁ := by
  have hT := isDirac_neg (QuaternionBundle.exists_isDirac_hessian
    N.datum.bundle.isConnection_zero.1).choose_spec.choose_spec
  exact (exists_isSlidingTerm h hT).elim fun K hK =>
    SliceDatum.line_mem_lines h hK.1 hc h₀ h₁

end FurtherProofs.InstantonKnot
