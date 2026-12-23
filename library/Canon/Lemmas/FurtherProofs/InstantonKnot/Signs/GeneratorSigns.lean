/-
Framings of the generators of a Floer slice have signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DeformedTerms

/-!
# The framing of a generator

The official orientation of a critical connection is a framing of an operator on paths of pairs
which is complex linear early and the linearised equation late.  The constant path at the connection
is a trajectory, so the framing has a sign over the cylinder after each small exponential weight.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsCritical.isTrajectory`: constant trajectories.
* `FurtherProofs.InstantonKnot.FloerSlice.eventually_exists_hasSign`: the sign.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion
open Filter Manifold Module InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- **A critical connection** is a constant trajectory. -/
theorem SliceTerm.IsCritical.isTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
    {F : QuaternionBundle T} {S : SliceTerm F} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsCritical X) : S.IsTrajectory X X fun _ => X where
  isFlowLine := ⟨h.1.path, fun t _ x => by
    rw [(S.isCritical_iff.1 h).2, neg_zero]
    exact hasDerivAt_const t _⟩
  exists_velocity_le := ⟨1, one_pos, 0, fun t x => by simp [pathVelocity]⟩
  tendsto_atBot _ := tendsto_const_nhds
  tendsto_atTop _ := tendsto_const_nhds

namespace SliceDatum

/-- The terms of switched operators. -/
private theorem apply_coe {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {P : End ℝ S} {hP : SolvableOperator (-P)} {Q : EReal → End ℝ S} {J : End ℝ S} {θ : EReal → ℝ}
    {K : C(EReal × EReal, UniformSpace.Completion S →L[ℝ] UniformSpace.Completion S)}
    (hK : IsSlidingTerm hP (fun p q => switchedTerm (-P) (Q q - P) J (θ p)) K) (t : ℝ) (p q : EReal)
    (u : S) : K (t + p, t + q) u = (switchedTerm (-P) (Q (t + q) + -P) J (θ (t + p)) u : S) := by
  rw [← sub_eq_add_neg]
  exact (hK.isOrderZero p q).apply_coe t u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}

variable (N) in
/-- The Hessian of the reference connection is of Dirac type. -/
private theorem exists_isDirac : ∃ b c, N.bundle.imaginaryPairs.readings.IsDirac (finBasis ℝ E)
    (-N.bundle.hessian N.bundle.isConnection_zero.1) b c :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  ⟨_, _, isDirac_neg h⟩

variable {v : N.UnitForm} {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.term.IsTrajectory X Y a)
  {hA : SolvableOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)}
  {K : C(EReal × EReal, N.ZeroTerm)}
  (hK : IsSlidingTerm hA (h.switchedHessian (-v.sections) switchTime) K)

include hK in
/-- The operators over the cylinder along a trajectory. -/
private theorem evolution_eq {δ : ℝ} {p q : EReal} {c : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t : ℝ, IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds (t + q)))
      (switchTime (t + p)) δ (c t)) :
    N.bundle.imaginaryPairs.evolution pairSymbol c = slidingOperator pairSymbol K δ p q :=
  evolution_eq_slidingOperator fun t => (hc t).eq (isDeformedTerm_sub_smul
    (T := -N.bundle.hessian N.bundle.isConnection_zero.1)
    (fun u => by rw [QuaternionBundle.hessian_eq_operator]; rfl) (apply_coe hK t p q))

variable (hA) in
/-- The points of every order are sections. -/
private theorem hasSmoothCore : HasSmoothCore hA :=
  let ⟨_, _, h⟩ := N.exists_isDirac
  hasSmoothCore_of_isDirac h

include hK in
/-- **Framings along a trajectory** have signs. -/
private theorem eventually_hasSign {X₀ : Type*} [AddCommGroup X₀] [Module ℝ X₀]
    {U : Submodule ℝ X₀} {Φ : U →ₗ[ℝ] ℝ → SmoothSection N.bundle.imaginaryPairs}
    (hΦ : IsSlowSpace hA Φ 0) {D : EReal → EReal → X₀ → X₀}
    (hK' : ∀ p q (u : SmoothSection N.bundle.imaginaryPairs),
      (K (p, q)).adjoint u = h.switchedHessian v.sections switchTime p q u)
    (hD : ∀ p q, IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
      (fun t : ℝ => h.switchedHessian (-v.sections) switchTime (t + p) (t + q)) Φ (D p q))
    {Q₀ : Set (X₀ → ℝ)} {p q : EReal} {f : Border X₀ X₀} (hf : f.IsFraming (D p q) U U Q₀)
    [Nonempty N.Slice] :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {c : ℝ →ᵇ N.ZeroTerm},
      (∀ t : ℝ, IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds (t + q)))
        (switchTime (t + p)) δ (c t)) → ∀ σ, ∃ s, (hΦ.fasterSpaces hδ).HasSign
          (N.bundle.imaginaryPairs.evolution pairSymbol c) σ f s := by
  have h0 := hK.eventually_exists_hasSign (β := pairSymbol) hK' (hasSmoothCore hA)
    hΦ hD N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (by rw [QuaternionBundle.hessian_eq_operator]; rfl) hf
  refine h0.mono fun δ h1 hδ c hc σ => ?_
  exact (congrArg (fun L => ∃ s, (hΦ.fasterSpaces hδ).HasSign L σ f s) (evolution_eq h hK hc)).mpr
    (h1 hδ σ)

end SliceDatum

namespace FloerSlice

open SliceDatum

variable {N : FloerSlice}
  {hA : SolvableOperator (-N.datum.bundle.hessian N.datum.bundle.isConnection_zero.1)}
  (hΦ : IsSlowSpace hA (Official.sectionPath N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection) 0)

/-- The operator of a generator. -/
private theorem endOperator_eq {α : FrameOneForm N.data.atlas}
    (hα : N.reference.bundle.IsConnection α) {X : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hX : X = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (α - N.reference.form)) :
    endOperator N.orientation.field N.data.perturbation N.reference.spin α =
      Official.switchedOperator N.orientation.field N.data.perturbation N.reference.spin
        (fun q => N.connection (withEnds X X (fun _ => X) q)) 0 ⊥ := by
  have h : N.connection X = α := by
    subst hX
    exact (congrArg (N.reference.form + ·) (Official.ofForm_toForm _ _ _ N.reference.isConnection
      (isOneForm_sub hα N.reference.isConnection))).trans (add_sub_cancel _ _)
  subst h
  simp only [endOperator, Official.switchedOperator, add_zero, EReal.add_bot]
  rfl

/-- **The framing of a generator** has a sign for small weights. -/
theorem eventually_exists_hasSign {α : FrameOneForm N.data.atlas}
    (hα : N.reference.bundle.IsConnection α) {X : {B // N.datum.term.IsCritical B}}
    (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (α - N.reference.form))
    {f : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
    (hf : f.IsFraming (endOperator N.orientation.field N.data.perturbation N.reference.spin α)
      (weightedSections N.reference.bundle) (weightedSections N.reference.bundle)
        (testForms N.data.atlas)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {c : ℝ →ᵇ N.datum.ZeroTerm},
      (∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) (switchTime t) δ (c t)) →
        ∀ σ, ∃ s, (hΦ.fasterSpaces hδ).HasSign
          (N.datum.bundle.imaginaryPairs.evolution pairSymbol c) σ f s := by
  have h := X.2.isTrajectory
  have hT := N.datum.exists_isDirac.choose_spec.choose_spec
  have : Nonempty N.datum.Slice := (inferInstance : Nonempty N.Space)
  refine (exists_isSlidingTerm h hT).elim fun K hK =>
    (eventually_hasSign h hK.1 hΦ hK.2 (isPathOperator_switchedOperator h hT)
      (endOperator_eq hα hX ▸ hf)).mono fun δ h1 hδ c hc => h1 hδ fun t => ?_
  rw [add_zero]
  exact hc t

end FloerSlice

end FurtherProofs.InstantonKnot
