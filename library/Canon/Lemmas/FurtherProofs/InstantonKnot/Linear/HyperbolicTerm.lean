/-
Constant equations that are bounded below, their weights and isometries.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionCongr
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndGrowth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EvolutionFredholm

/-!
# Hyperbolic limits

An evolution equation over the line is Fredholm if its limits are bounded below on paths.  This
holds for the equation `d/dt + T + B` with a regular operator `T` after an exponential weight which
is no real part of an eigenvalue of `T + B`, and so after every small one.  Isometries carry such
equations to each other.

## Main definitions

* `FurtherProofs.InstantonKnot.termCongr U`: terms read through an isometry.
* `FurtherProofs.InstantonKnot.HasRates φ a b`: exponents which are linear at both ends.
* `FurtherProofs.InstantonKnot.weightedTerm U h B`: the same after an exponential weight.

## Main results

* `FurtherProofs.InstantonKnot.exists_isHyperbolic`,
  `FurtherProofs.InstantonKnot.exists_isHyperbolic_sub_smul`: the lower bounds.
* `FurtherProofs.InstantonKnot.isWeak_termCongr_iff`: weak solutions and isometries.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Hyperbolic

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q Q' : End ℝ S}
  (hT : SpectralFlow.RegularOperator T) {B : Completion S →L[ℝ] Completion S}
  (hQ : ∀ v : S, B v = Q v) (hQ' : ∀ v : S, ContinuousLinearMap.adjoint B v = Q' v)

/-- The lower bound may be made smaller. -/
theorem IsHyperbolic.mono {b c : ℝ} (h : IsHyperbolic T B c) (hb : 0 ≤ b) (hbc : b ≤ c) :
    IsHyperbolic T B b :=
  h.imp fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1, h.2.2.mono hb hbc⟩

include hQ hQ'

private theorem norm_apply_le_and_inner_eq :
    (∀ u, ‖Q u‖ ≤ ‖B‖ * ‖u‖) ∧ ∀ u v, ⟪Q u, v⟫ = ⟪u, Q' v⟫ := by
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · rw [← Completion.norm_coe, ← hQ, ← Completion.norm_coe u]
    exact B.le_opNorm _
  · rw [← Completion.inner_coe, ← hQ, ← ContinuousLinearMap.adjoint_inner_right, hQ',
      Completion.inner_coe]

omit hT in
private theorem isHyperbolic_sub_smul {c m : ℝ}
    (h : IsPathBounded (T + Q - m • LinearMap.id) (T + Q' - m • LinearMap.id) c) :
    IsHyperbolic T (B - m • ContinuousLinearMap.id ℝ (Completion S)) c := by
  refine ⟨Q - m • LinearMap.id, Q' - m • LinearMap.id, fun v => ?_, fun v => ?_, ?_⟩
  · simp [hQ, Completion.coe_sub]
  · simp [hQ', Completion.coe_sub, ContinuousLinearMap.adjoint_id]
  · simpa only [add_sub_assoc] using h

include hT

/-- **Constant equations** are bounded below after a weight which is no real part of an
eigenvalue. -/
theorem exists_isHyperbolic {m : ℝ}
    (h : ∀ τ x y, IsWeakEigenvector (T + Q') m τ x y → x = 0 ∧ y = 0) :
    ∃ c > 0, IsHyperbolic T (B - m • ContinuousLinearMap.id ℝ (Completion S)) c := by
  have h1 := norm_apply_le_and_inner_eq hQ hQ'
  obtain ⟨c, hc, hb⟩ := exists_isPathBounded hT h1.1 h1.2 (isCompact_singleton (x := m))
    fun m' hm => by rwa [mem_singleton_iff.1 hm]
  exact ⟨c, hc, isHyperbolic_sub_smul hQ hQ' (hb m rfl)⟩

/-- **Constant equations after a small weight** are bounded below. -/
theorem exists_isHyperbolic_sub_smul : ∃ γ > 0, ∀ η : ℝ, 0 < η → η ≤ γ →
    ∃ c > 0, IsHyperbolic T (B - η • ContinuousLinearMap.id ℝ (Completion S)) c := by
  have h1 := norm_apply_le_and_inner_eq hQ hQ'
  obtain ⟨γ, hγ, hb⟩ := exists_isPathBounded_sub_smul hT h1.1 h1.2
  refine ⟨γ, hγ, fun η hη hηγ => ?_⟩
  obtain ⟨c, hc, hc'⟩ := hb η hη
  exact ⟨c, hc, isHyperbolic_sub_smul hQ hQ' (hc' η (le_abs_self η) ((abs_of_pos hη).trans_le hηγ))⟩

end Hyperbolic

/-- The exponent `φ` of a weight is `a t` early and `b t` late, up to constants. -/
structure HasRates (φ : ℝ → ℝ) (a b : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  eventuallyEq_atBot : ∃ c, φ =ᶠ[atBot] fun t => a * t + c
  eventuallyEq_atTop : ∃ c, φ =ᶠ[atTop] fun t => b * t + c

theorem hasRates_weightExponent (a b : ℝ) : HasRates (weightExponent a b) a b where
  contDiff := contDiff_weightExponent a b
  eventuallyEq_atBot := ⟨0, (eventually_lt_atBot (-1)).mono fun t ht =>
    (weightExponent_eventuallyEq_atBot a b t ht).self_of_nhds.trans (add_zero _).symm⟩
  eventuallyEq_atTop := ⟨0, (eventually_gt_atTop 1).mono fun t ht =>
    (weightExponent_eventuallyEq_atTop a b t ht).self_of_nhds.trans (add_zero _).symm⟩

theorem hasRates_mul (a : ℝ) : HasRates (fun t => a * t) a a where
  contDiff := contDiff_const.mul contDiff_id
  eventuallyEq_atBot := ⟨0, .of_forall fun _ => (add_zero _).symm⟩
  eventuallyEq_atTop := ⟨0, .of_forall fun _ => (add_zero _).symm⟩

namespace HasRates

variable {φ ψ : ℝ → ℝ} {a b : ℝ} (h : HasRates φ a b)

/-- A continuous function which is eventually constant at both ends is bounded. -/
private theorem exists_abs_le {f : ℝ → ℝ} (hf : Continuous f) {c c' : ℝ}
    (h : f =ᶠ[atBot] fun _ => c) (h' : f =ᶠ[atTop] fun _ => c') : ∃ C, ∀ t, |f t| ≤ C := by
  obtain ⟨m, hm⟩ := eventually_atBot.1 h
  obtain ⟨M, hM⟩ := eventually_atTop.1 h'
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (max |c| |c'|), fun t => ?_⟩
  by_cases h1 : t ≤ m
  · exact (congrArg _ (hm t h1)).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  by_cases h2 : M ≤ t
  · exact (congrArg _ (hM t h2)).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hC t ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩).trans (le_max_left _ _)

include h

theorem eventuallyEq_deriv_atBot : deriv φ =ᶠ[atBot] fun _ => a := by
  obtain ⟨c, hc⟩ := h.eventuallyEq_atBot
  obtain ⟨m, hm⟩ := eventually_atBot.1 hc
  filter_upwards [eventually_lt_atBot m] with t ht
  have h1 : φ =ᶠ[𝓝 t] fun t => a * t + c := by
    filter_upwards [Iio_mem_nhds ht] with s hs using hm s (le_of_lt hs)
  simp [h1.deriv_eq]

theorem eventuallyEq_deriv_atTop : deriv φ =ᶠ[atTop] fun _ => b := by
  obtain ⟨c, hc⟩ := h.eventuallyEq_atTop
  obtain ⟨m, hm⟩ := eventually_atTop.1 hc
  filter_upwards [eventually_gt_atTop m] with t ht
  have h1 : φ =ᶠ[𝓝 t] fun t => b * t + c := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hm s (le_of_lt hs)
  simp [h1.deriv_eq]

/-- The rate of a weight at each time. -/
def rate : ℝ →ᵇ ℝ :=
  have h1 := exists_abs_le ((contDiff_infty_iff_deriv.1 h.contDiff).2.continuous)
    h.eventuallyEq_deriv_atBot h.eventuallyEq_deriv_atTop
  .ofNormedAddCommGroup (deriv φ) (contDiff_infty_iff_deriv.1 h.contDiff).2.continuous h1.choose
    h1.choose_spec

/-- **Weights with the same rates** are equivalent. -/
theorem weightedBounded_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h' : HasRates ψ a b) : (weightedBounded φ : Submodule ℝ (ℝ → H)) ≤ weightedBounded ψ := by
  obtain ⟨c, hc⟩ := h.eventuallyEq_atBot
  obtain ⟨c', hc'⟩ := h'.eventuallyEq_atBot
  obtain ⟨d, hd⟩ := h.eventuallyEq_atTop
  obtain ⟨d', hd'⟩ := h'.eventuallyEq_atTop
  obtain ⟨K, hK⟩ := exists_abs_le (h'.contDiff.continuous.sub h.contDiff.continuous)
    (c := c' - c) (c' := d' - d) (by filter_upwards [hc, hc'] with t h1 h2; simp [h1, h2])
    (by filter_upwards [hd, hd'] with t h1 h2; simp [h1, h2])
  rintro v ⟨hv, C, hC⟩
  refine ⟨hv, Real.exp K * C, fun t => ?_⟩
  have h1 : Real.exp (ψ t) • v t = Real.exp (ψ t - φ t) • Real.exp (φ t) • v t := by
    rw [smul_smul, ← Real.exp_add, sub_add_cancel]
  rw [h1, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hK t))) (hC t) (norm_nonneg _)
    (Real.exp_pos K).le

end HasRates

section Isometry

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')

/-- Bounded operators on the completions are carried along an isometry. -/
def termCongr : (Completion S →L[ℝ] Completion S) →L[ℝ] Completion S' →L[ℝ] Completion S' :=
  (completionCongr U).toContinuousLinearEquiv.arrowCongr
    (completionCongr U).toContinuousLinearEquiv

theorem termCongr_apply (B : Completion S →L[ℝ] Completion S) (x : Completion S) :
    termCongr U B (completionCongr U x) = completionCongr U (B x) :=
  congrArg (fun x => completionCongr U (B x)) ((completionCongr U).symm_apply_apply x)

theorem adjoint_termCongr (B : Completion S →L[ℝ] Completion S) :
    ContinuousLinearMap.adjoint (termCongr U B) = termCongr U (ContinuousLinearMap.adjoint B) :=
  (map_star (completionCongr U).conjStarAlgEquiv B).symm

variable {φ : ℝ → ℝ} {a b : ℝ}

/-- The terms of an equation read through the isometry `U`, for the products of the solutions with
the weight `exp φ`. -/
def weightedTerm (h : HasRates φ a b) (B : ℝ →ᵇ Completion S →L[ℝ] Completion S) :
    ℝ →ᵇ Completion S' →L[ℝ] Completion S' :=
  (termCongr U).compLeftContinuousBounded ℝ B -
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (.id ℝ (Completion S'))).compLeftContinuousBounded ℝ
      h.rate

theorem weightedTerm_apply (h : HasRates φ a b) (B : ℝ →ᵇ Completion S →L[ℝ] Completion S)
    (t : ℝ) : weightedTerm U h B t = termCongr U (B t) - deriv φ t • .id ℝ _ := rfl

variable {U}

/-- The limits of the terms. -/
private theorem tendsto_weightedTerm {l : Filter ℝ} (hφ : HasRates φ a b) {c : ℝ}
    {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {B₀ : Completion S →L[ℝ] Completion S}
    (h : Tendsto B l (𝓝 B₀)) (h' : deriv φ =ᶠ[l] fun _ => c) :
    Tendsto (weightedTerm U hφ B) l (𝓝 (termCongr U (B₀ - c • .id ℝ _))) := by
  have h1 : termCongr U (.id ℝ _) = .id ℝ _ :=
    ContinuousLinearMap.ext fun x => (completionCongr U).apply_symm_apply x
  rw [map_sub, map_smul, h1]
  exact (((termCongr U).continuous.tendsto B₀).comp h).sub
    ((tendsto_const_nhds.congr' h'.symm).smul_const _)

theorem tendsto_weightedTerm_atBot (hφ : HasRates φ a b)
    {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {B₀ : Completion S →L[ℝ] Completion S}
    (h : Tendsto B atBot (𝓝 B₀)) :
    Tendsto (weightedTerm U hφ B) atBot (𝓝 (termCongr U (B₀ - a • .id ℝ _))) :=
  tendsto_weightedTerm hφ h hφ.eventuallyEq_deriv_atBot

theorem tendsto_weightedTerm_atTop (hφ : HasRates φ a b)
    {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {B₀ : Completion S →L[ℝ] Completion S}
    (h : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (weightedTerm U hφ B) atTop (𝓝 (termCongr U (B₀ - b • .id ℝ _))) :=
  tendsto_weightedTerm hφ h hφ.eventuallyEq_deriv_atTop

variable {T : End ℝ S} {A : End ℝ S'} (h : ∀ v, A (U v) = U (T v))

include h

/-- Weak solutions are carried along an isometry. -/
theorem isWeak_termCongr_iff {B : ℝ → Completion S →L[ℝ] Completion S} {f x : ℝ → Completion S} :
    IsWeak toCompletion (-(toCompletion ∘ₗ A)) (fun t => termCongr U (B t))
      (fun t => completionCongr U (f t)) (fun t => completionCongr U (x t)) ↔
        IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x := by
  have h1 (v : S) : (toCompletion (U v) : Completion S') = completionCongr U (toCompletion v) :=
    (completionCongr_coe U v).symm
  refine U.surjective.forall.trans (forall_congr' fun v => forall_congr' fun t => ?_)
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, h, h1, ← map_neg, termCongr_apply,
    LinearIsometryEquiv.inner_map_map]

omit h in
/-- Lower bounds on paths are carried along an isometry. -/
theorem IsPathBounded.congr {D D' : End ℝ S} {D₁ D₁' : End ℝ S'} {c : ℝ}
    (h : IsPathBounded D D' c) (hD : ∀ v, D₁ (U v) = U (D v)) (hD' : ∀ v, D₁' (U v) = U (D' v)) :
    IsPathBounded D₁ D₁' c := by
  have h1 (v : S') : D (U.symm v) = U.symm (D₁ v) := by
    rw [← U.symm_apply_apply (D _), ← hD, U.apply_symm_apply]
  have h2 (v : S') : D' (U.symm v) = U.symm (D₁' v) := by
    rw [← U.symm_apply_apply (D' _), ← hD', U.apply_symm_apply]
  have h3 {u u' : ℝ → S'} (hu : ∀ t, HasDerivAt u (u' t) t) (t : ℝ) :
      HasDerivAt (fun s => U.symm (u s)) (U.symm (u' t)) t :=
    U.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (hu t)
  have h4 {u : ℝ → S'} (hs : HasCompactSupport u) : HasCompactSupport fun s => U.symm (u s) :=
    hs.comp_left (map_zero U.symm)
  refine ⟨fun v w => ?_, fun {u u'} hu hu' hDu hDu' hs => ?_, fun {u u'} hu hu' hDu hDu' hs => ?_⟩
  · rw [← U.symm.inner_map_map, ← h1, h.inner_eq, h2, U.symm.inner_map_map]
  · have := h.mul_integral_norm_sq_le (h3 hu) (U.symm.continuous.comp hu')
      (by simpa only [h1] using! U.symm.continuous.comp hDu)
      (by simpa only [h2] using! U.symm.continuous.comp hDu') (h4 hs)
    simpa only [h1, ← map_add, U.symm.norm_map] using this
  · have := h.mul_integral_norm_sq_le_adjoint (h3 hu) (U.symm.continuous.comp hu')
      (by simpa only [h1] using! U.symm.continuous.comp hDu)
      (by simpa only [h2] using! U.symm.continuous.comp hDu') (h4 hs)
    simpa only [h2, ← map_sub, U.symm.norm_map] using this

/-- Lower bounds on paths are carried along an isometry. -/
theorem IsHyperbolic.termCongr {B : Completion S →L[ℝ] Completion S} {c : ℝ}
    (hB : IsHyperbolic T B c) : IsHyperbolic A (termCongr U B) c := by
  obtain ⟨Q, Q', hQ, hQ', hb⟩ := hB
  have h1 (R : End ℝ S) (v : S) : U.toLinearEquiv.conj R (U v) = U (R v) :=
    congrArg (fun v => U (R v)) (U.symm_apply_apply v)
  have h2 {B : Completion S →L[ℝ] Completion S} {R : End ℝ S}
      (hR : ∀ v : S, B v = (R v : Completion S)) (v : S') :
      InstantonKnot.termCongr U B v = (U.toLinearEquiv.conj R v : Completion S') := by
    obtain ⟨v, rfl⟩ := U.surjective v
    rw [← completionCongr_coe, termCongr_apply, hR, completionCongr_coe, h1]
  refine ⟨_, U.toLinearEquiv.conj Q', h2 hQ, fun v => ?_,
    hb.congr (U := U) (fun v => ?_) fun v => ?_⟩
  · rw [adjoint_termCongr]
    exact h2 hQ' v
  all_goals simp only [LinearMap.add_apply, h, h1, map_add]

end Isometry

end FurtherProofs.InstantonKnot
