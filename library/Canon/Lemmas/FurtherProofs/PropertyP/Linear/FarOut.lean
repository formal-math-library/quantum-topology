/-
Estimates for twisted functions with support far out follow from those for smooth functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# Twisted functions with support far out

The twisted functions of class `L²_1` with support far out are limits of smooth ones with compact
support which is nearly as far out.

## Main definitions

* `FurtherProofs.PropertyP.twistedJetSmul`: multiplication of twisted jets by an invariant
  function.

## Main results

* `FurtherProofs.PropertyP.norm_twistedValue_le_of_smooth`: a lower bound for smooth functions
  holds for all functions of class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {θ : M → ℝ}

/-- Multiplication of twisted jets by an invariant function. -/
def twistedJetSmul (ht : IsTwist e q) (hr : IsIsometricAction r V₀)
    (he : IsLocalFrameOn I E ∞ e univ) (hθ : IsBoundedCutoff e θ)
    (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) : TwistedJets r V₀ he →L[ℝ] TwistedJets r V₀ he :=
  (jetSmul he hθ ∘L (twistedJets r V₀ he).subtypeL).codRestrict (twistedJets r V₀ he) fun J =>
    (mem_twistedJets_iff ht hr _).2 (by
      have h := jetValue_jetSmul hθ J.1
      exact h ▸ lpSmul_mem_twistedLp hθ hθG (jetValue_mem_twistedLp J.2))

/-- Products of smooth twisted functions with invariant functions. -/
theorem IsSmoothJet.twistedJetSmul {J : TwistedJets r V₀ he} {w : M → V} (h : IsSmoothJet J w)
    (ht : IsTwist e q) (hr : IsIsometricAction r V₀) (hθ : IsBoundedCutoff e θ)
    (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) :
    IsSmoothJet (twistedJetSmul ht hr he hθ hθG J) fun x => θ x • w x where
  contMDiff := hθ.contMDiff.smul h.contMDiff
  isCarried := ⟨fun x => V₀.smul_mem _ (h.isCarried.mem x), fun g x => by
    rw [hθG, h.isCarried.smul, map_smul]⟩
  ae_eq := by
    filter_upwards [coeFn_jetSmul he hθ J.1, h.ae_eq] with x h1 h2
    refine h1.trans ?_
    rw [h2]
    refine Prod.ext rfl (funext fun i => ?_)
    exact (frameDeriv_fun_smul e i (hθ.contMDiff.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp))).symm

/-- **A lower bound for smooth functions** with compact support far out holds for all twisted
functions of class `L²_1` with support far out. -/
theorem norm_twistedValue_le_of_smooth {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (ht : IsTwist e q) (hr : IsIsometricAction r V₀)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : TwistedJets r V₀ he →L[ℝ] X}
    {C R : ℝ} (hT : ∀ (J : TwistedJets r V₀ he) (w : M → V), IsSmoothJet J w →
      HasCompactSupport w → tsupport w ⊆ {x | R < τ x} → ‖twistedValue r V₀ he J‖ ≤ C * ‖T J‖)
    (J : TwistedJets r V₀ he) (hJ : J.1 ∈ supportedJets V he {x | R + 3 ≤ τ x}) :
    ‖twistedValue r V₀ he J‖ ≤ C * ‖T J‖ := by
  have hθ := hτ.isBoundedCutoff_one_sub_step (R + 1)
  set S := twistedJetSmul ht hr he hθ fun g x => by rw [hτG]
  have h1 : ‖twistedValue r V₀ he (S J)‖ ≤ C * ‖T (S J)‖ := by
    refine induction_on_twisted ht hr.isTwistedProjection hτ
      (Q := fun J => ‖twistedValue r V₀ he (S J)‖ ≤ C * ‖T (S J)‖) (isClosed_le
        ((twistedValue r V₀ he).continuous.comp S.continuous).norm
        (continuous_const.mul (T.continuous.comp S.continuous).norm))
      (fun J w hw hwc hwr hJ => ?_) J
    refine hT (S J) _ (IsSmoothJet.twistedJetSmul ⟨hw, hwr, hJ⟩ ht hr hθ _) hwc.smul_left ?_
    refine (closure_minimal (fun x hx => ?_) (isClosed_le continuous_const
      hτ.contMDiff.continuous) : _ ⊆ {x | R + 1 ≤ τ x}).trans
        fun x (hx : R + 1 ≤ τ x) => (by linarith : R < τ x)
    by_contra hx'
    refine hx ?_
    simp only
    rw [stepCutoff_eq_one (not_le.1 hx').le, sub_self, zero_smul]
  have h2 : S J = J := by
    refine Subtype.ext (Subtype.ext (Lp.ext ?_))
    filter_upwards [coeFn_jetSmul he hθ J.1, mem_supportedJets.1 hJ] with x h2 h3
    refine h2.trans ?_
    by_cases hx : R + 3 ≤ τ x
    · have h4 : (fun y => 1 - stepCutoff (R + 1) (τ y)) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [hτ.contMDiff.continuous.continuousAt.eventually
          (lt_mem_nhds (by linarith : R + 2 < τ x))] with y hy
        rw [stepCutoff_eq_zero (by linarith), sub_zero]
      have h5 (i : ι) : frameDeriv e i (fun y => 1 - stepCutoff (R + 1) (τ y)) x = 0 := by
        unfold frameDeriv
        rw [h4.mfderiv_eq, mfderiv_const]
        rfl
      simp [h4.self_of_nhds, h5]
    · rw [h3 hx]
      exact Prod.ext (smul_zero _) (funext fun i => by simp)
  rwa [h2] at h1

end FurtherProofs.PropertyP
