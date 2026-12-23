/-
Evolution operators over cylinders with limits are Fredholm.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.BoundedBelow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Evolution
import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# Fredholm evolution operators

The operator `d/dt + D + B(t)` on the sections over a cylinder is Fredholm if the operators `B(t)`
converge in both directions and the operators with the limits are bounded below on paths.  It is an
isomorphism if `B(t)` is constant.

## Main definition

* `FurtherProofs.InstantonKnot.IsHyperbolic D B c`: the operator `d/dt + D + B` is bounded below.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.adjoint_sliceTerm`: the adjoint of a slice term.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.coeFn_sliceEquiv_evolution`: the operator on
  smooth sections.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.isFredholm_evolution`: the theorem.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.isInvertible_evolution`: constant terms.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace Module
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (IsExhaustion IsLayered coeFn_lpSmul lpSmul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Path

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D₀ D₀' D₁ D₁' : End ℝ S}
  {c : ℝ} {p p' : ℝ → S} {g : ℝ → Completion S}

private theorem integrable_sq_mul {X : Type*} [NormedAddCommGroup X] {χ : ℝ → ℝ} (hχ : Continuous χ)
    {f : ℝ → X} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable fun t => χ t ^ 2 * ‖f t‖ ^ 2 := by
  have h1 : HasCompactSupport fun t => ‖f t‖ ^ 2 :=
    hs.norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  exact ((hχ.pow 2).mul (hf.norm.pow 2)).integrable_of_hasCompactSupport h1.mul_left

/-- The lower bound on the part of a path which lies in one direction. -/
private theorem IsPathBounded.mul_integral_le (h : IsPathBounded D₁ D₁' c) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (hD : Continuous fun t => D₁ (p t)) (hD' : Continuous fun t => D₁' (p t))
    (hs : HasCompactSupport p) (h0 : ∀ t, deriv χ t • p t = 0)
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hB : ∀ t, χ t ≠ 0 → ‖((p' t + D₁ (p t) : S) : Completion S) - g t‖ ≤ c / 2 * ‖p t‖) :
    c ^ 2 / 2 * ∫ t, χ t ^ 2 * ‖p t‖ ^ 2 ≤ 2 * ∫ t, χ t ^ 2 * ‖g t‖ ^ 2 := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hd (t : ℝ) : HasDerivAt (fun t => χ t • p t) (χ t • p' t) t := by
    have h1 := (hχ.differentiable (by simp) t).hasDerivAt.smul (hp t)
    rwa [h0, add_zero] at h1
  have h1 := h.mul_integral_norm_sq_le hd (hχ.continuous.smul hp')
    ((hχ.continuous.smul hD).congr fun t => (map_smul D₁ _ _).symm)
    ((hχ.continuous.smul hD').congr fun t => (map_smul D₁' _ _).symm) hs.smul_left
  have hi := integrable_sq_mul hχ.continuous hpc hs
  have hi' := integrable_sq_mul hχ.continuous hg hgs
  have h2 (t : ℝ) : ‖χ t • p' t + D₁ (χ t • p t)‖ ^ 2 ≤
      2 * (χ t ^ 2 * ‖g t‖ ^ 2) + c ^ 2 / 2 * (χ t ^ 2 * ‖p t‖ ^ 2) := by
    rw [map_smul, ← smul_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne (χ t) 0 with hc | hc
    · simp [hc]
    have h3 : ‖p' t + D₁ (p t)‖ ≤ ‖g t‖ + c / 2 * ‖p t‖ := by
      rw [← Completion.norm_coe]
      exact (norm_le_norm_add_norm_sub' _ (g t)).trans (add_le_add le_rfl (hB t hc))
    have h4 : ‖p' t + D₁ (p t)‖ ^ 2 ≤ 2 * ‖g t‖ ^ 2 + c ^ 2 / 2 * ‖p t‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (by
        nlinarith [sq_nonneg (‖g t‖ - c / 2 * ‖p t‖)])
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (χ t))]
  have h3 := integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _)
      ((hi'.const_mul 2).add (hi.const_mul _)) (.of_forall h2)
  simp only [Pi.add_apply] at h3
  rw [integral_add (hi'.const_mul 2) (hi.const_mul _), integral_const_mul, integral_const_mul] at h3
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  linarith

/-- The smooth step is constant at large times. -/
private theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : 1 < |t|) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_abs.1 ht with h | h
  · refine (EventuallyEq.deriv_eq (f := fun _ => 1) ?_).trans (deriv_const t 1)
    filter_upwards [lt_mem_nhds h] with s hs using Real.smoothTransition.one_of_one_le hs.le
  · refine (EventuallyEq.deriv_eq (f := fun _ => 0) ?_).trans (deriv_const t 0)
    filter_upwards [gt_mem_nhds (show t < 0 by linarith)] with s hs using
      Real.smoothTransition.zero_of_nonpos hs.le

/-- The lower bound for a path which vanishes at small times. -/
private theorem sq_mul_integral_le (h₀ : IsPathBounded D₀ D₀' c) (h₁ : IsPathBounded D₁ D₁' c)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p') (hD₀ : Continuous fun t => D₀ (p t))
    (hD₀' : Continuous fun t => D₀' (p t)) (hD₁ : Continuous fun t => D₁ (p t))
    (hD₁' : Continuous fun t => D₁' (p t)) (hs : HasCompactSupport p)
    (h0 : ∀ t, |t| ≤ 1 → p t = 0) (hg : Continuous g) (hgs : HasCompactSupport g)
    (hB₀ : ∀ t < 0, ‖((p' t + D₀ (p t) : S) : Completion S) - g t‖ ≤ c / 2 * ‖p t‖)
    (hB₁ : ∀ t > 0, ‖((p' t + D₁ (p t) : S) : Completion S) - g t‖ ≤ c / 2 * ‖p t‖) :
    (c / 2) ^ 2 * ∫ t, ‖p t‖ ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 := by
  set χ := Real.smoothTransition
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  have hχ' : ContDiff ℝ ∞ fun t => χ (-t) := hχ.comp contDiff_neg
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hχ0 (t : ℝ) (ht : χ t ≠ 0) : 0 < t := not_le.1 fun h =>
    ht (Real.smoothTransition.zero_of_nonpos h)
  have hd (t : ℝ) : deriv χ t • p t = 0 := by
    rcases le_or_gt |t| 1 with h | h
    · rw [h0 t h, smul_zero]
    · rw [deriv_smoothTransition_eq_zero h, zero_smul]
  have hd' (t : ℝ) : deriv (fun t => χ (-t)) t • p t = 0 := by
    rcases le_or_gt |t| 1 with h | h
    · rw [h0 t h, smul_zero]
    · rw [deriv_comp_neg, deriv_smoothTransition_eq_zero (by rwa [abs_neg]), neg_zero, zero_smul]
  have e₁ := h₁.mul_integral_le hχ hp hp' hD₁ hD₁' hs hd hg hgs fun t ht => hB₁ t (hχ0 t ht)
  have e₀ := h₀.mul_integral_le hχ' hp hp' hD₀ hD₀' hs hd' hg hgs fun t ht =>
    hB₀ t (neg_pos.1 (hχ0 _ ht))
  have i₁ := integrable_sq_mul hχ.continuous hpc hs
  have i₀ := integrable_sq_mul hχ'.continuous hpc hs
  have j₁ := integrable_sq_mul hχ.continuous hg hgs
  have j₀ := integrable_sq_mul hχ'.continuous hg hgs
  have j := integrable_sq_mul (continuous_const (y := (1 : ℝ))) hg hgs
  simp only [one_pow, one_mul] at j
  have e : ∫ t, ‖p t‖ ^ 2 = (∫ t, χ t ^ 2 * ‖p t‖ ^ 2) + ∫ t, χ (-t) ^ 2 * ‖p t‖ ^ 2 := by
    rw [← integral_add i₁ i₀]
    refine integral_congr_ae (.of_forall fun t => ?_)
    rcases le_or_gt |t| 1 with h | h
    · simp [h0 t h]
    rcases lt_abs.1 h with h | h
    · simp [χ, Real.smoothTransition.one_of_one_le h.le,
        Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]
    · simp [χ, Real.smoothTransition.one_of_one_le h.le,
        Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith)]
  have e' : (∫ t, χ t ^ 2 * ‖g t‖ ^ 2) + ∫ t, χ (-t) ^ 2 * ‖g t‖ ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 := by
    rw [← integral_add j₁ j₀]
    refine integral_mono (j₁.add j₀) j fun t => ?_
    have h1 (s : ℝ) : χ s ^ 2 ≤ 1 :=
      pow_le_one₀ (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
    rcases le_total t 0 with h | h
    · simpa [χ, Real.smoothTransition.zero_of_nonpos h] using
        mul_le_of_le_one_left (sq_nonneg ‖g t‖) (h1 (-t))
    · simpa [χ, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 h)] using
        mul_le_of_le_one_left (sq_nonneg ‖g t‖) (h1 t)
  rw [e]
  nlinarith

/-- The operator `d/dt + D + B`, for a bounded operator `B` which with its adjoint acts on the
smooth vectors, is bounded below by `c` on paths. -/
def IsHyperbolic (D : End ℝ S) (B : Completion S →L[ℝ] Completion S) (c : ℝ) : Prop :=
  ∃ Q Q' : End ℝ S, (∀ v : S, B v = Q v) ∧ (∀ v : S, ContinuousLinearMap.adjoint B v = Q' v) ∧
    IsPathBounded (D + Q) (D + Q') c

/-- The formal adjoint. -/
theorem IsHyperbolic.neg_adjoint {D : End ℝ S} {B : Completion S →L[ℝ] Completion S}
    (h : IsHyperbolic D B c) : IsHyperbolic (-D) (-ContinuousLinearMap.adjoint B) c := by
  obtain ⟨Q, Q', h1, h2, h3⟩ := h
  refine ⟨-Q', -Q, fun v => ?_, fun v => ?_, ?_⟩
  · simp [h2, Completion.coe_neg]
  · simp [h1, Completion.coe_neg]
  · rw [← neg_add, ← neg_add]
    exact h3.neg_symm

/-- The lower bound for a path which vanishes up to large times. -/
theorem sq_mul_integral_le_of_isHyperbolic {D : End ℝ S}
    {B : ℝ → Completion S →L[ℝ] Completion S} {B₀ B₁ : Completion S →L[ℝ] Completion S}
    (hB : Continuous B) (h₀ : IsHyperbolic D B₀ c) (h₁ : IsHyperbolic D B₁ c) {R : ℝ} (hR : 1 ≤ R)
    (hB₀ : ∀ t ≤ -R, ‖B t - B₀‖ ≤ c / 2) (hB₁ : ∀ t ≥ R, ‖B t - B₁‖ ≤ c / 2)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p') (hD : Continuous fun t => D (p t))
    (hs : HasCompactSupport p) (h0 : ∀ t, |t| ≤ R → p t = 0) :
    (c / 2) ^ 2 * ∫ t, ‖p t‖ ^ 2 ≤
      ∫ t, ‖((p' t + D (p t) : S) : Completion S) + B t (p t)‖ ^ 2 := by
  obtain ⟨Q₀, Q₀', a₀, b₀, h₀⟩ := h₀
  obtain ⟨Q₁, Q₁', a₁, b₁, h₁⟩ := h₁
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hc : Continuous fun t => (p t : Completion S) := (Completion.continuous_coe S).comp hpc
  have hQ {Q : End ℝ S} {A : Completion S →L[ℝ] Completion S} (h : ∀ v : S, A v = Q v) :
      Continuous fun t => (D + Q) (p t) := by
    have h1 : Continuous fun t => (Q (p t) : Completion S) :=
      (A.continuous.comp hc).congr fun t => h (p t)
    exact hD.add ((Completion.isUniformInducing_coe S).isInducing.continuous_iff.2 h1)
  have hle {Q : End ℝ S} {A : Completion S →L[ℝ] Completion S} (h : ∀ v : S, A v = Q v) (t : ℝ)
      (ht : R < |t| → ‖B t - A‖ ≤ c / 2) : ‖((p' t + (D + Q) (p t) : S) : Completion S) -
        (((p' t + D (p t) : S) : Completion S) + B t (p t))‖ ≤ c / 2 * ‖p t‖ := by
    have e : ((p' t + (D + Q) (p t) : S) : Completion S) -
        (((p' t + D (p t) : S) : Completion S) + B t (p t)) = -(B t - A) (p t) := by
      rw [LinearMap.add_apply, ← add_assoc, Completion.coe_add, ← h, add_sub_add_left_eq_sub,
        sub_apply, neg_sub]
    rw [e, norm_neg]
    rcases le_or_gt |t| R with h' | h'
    · simp [h0 t h', Completion.coe_zero]
    · exact ((B t - A).le_of_opNorm_le (ht h') _).trans_eq (by rw [Completion.norm_coe])
  refine sq_mul_integral_le h₀ h₁ hp hp' (hQ a₀) (hQ b₀) (hQ a₁) (hQ b₁) hs
    (fun t ht => h0 t (ht.trans hR)) (((Completion.continuous_coe S).comp (hp'.add hD)).add
      (hB.clm_apply hc)) (hs.mono' fun t ht => ?_)
    (fun t ht => hle a₀ t fun h => hB₀ t ?_) fun t ht => hle a₁ t fun h => hB₁ t ?_
  · by_contra h
    have h1 : p' t = 0 := by
      rw [← (hp t).deriv]
      exact Function.notMem_support.1 fun h' => h (support_deriv_subset h')
    exact ht (by simp [h1, image_eq_zero_of_notMem_tsupport h, Completion.coe_zero])
  · rw [abs_of_neg ht] at h
    linarith
  · rw [abs_of_pos ht] at h
    exact h.le

/-- Paths with limits are near them at large times. -/
theorem exists_forall_norm_sub_le_of_tendsto {X : Type*} [NormedAddCommGroup X] {b : ℝ → X}
    {b₀ b₁ : X} (h₀ : Tendsto b atBot (𝓝 b₀)) (h₁ : Tendsto b atTop (𝓝 b₁)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, 1 ≤ R ∧ (∀ t ≤ -R, ‖b t - b₀‖ ≤ ε) ∧ ∀ t ≥ R, ‖b t - b₁‖ ≤ ε := by
  obtain ⟨a, ha⟩ := eventually_atBot.1
    ((tendsto_iff_norm_sub_tendsto_zero.1 h₀).eventually_le_const hε)
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((tendsto_iff_norm_sub_tendsto_zero.1 h₁).eventually_le_const hε)
  refine ⟨max 1 (max (-a) b), le_max_left _ _, fun t ht => ha t ?_, fun t ht => hb t ?_⟩
  · linarith [le_max_left (-a) b, le_max_right 1 (max (-a) b)]
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans ht

/-- Differences of adjoint operators. -/
theorem norm_neg_star_sub {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (B : ℝ →ᵇ X →L[ℝ] X) (A : X →L[ℝ] X) (t : ℝ) :
    ‖(-star B) t - -ContinuousLinearMap.adjoint A‖ = ‖B t - A‖ := by
  have h : (-star B) t - -ContinuousLinearMap.adjoint A =
      -ContinuousLinearMap.adjoint (B t - A) := by
    rw [map_sub]
    exact (neg_sub' _ _).symm
  rw [h, norm_neg, LinearIsometryEquiv.norm_map]

end Path

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {n : ℕ}
  {V : Type*} [NormedAddCommGroup V]

/-- A section whose support lies at large times vanishes at the other times. -/
private theorem eq_zero_of_tsupport_subset {u : ℝ × N → V} {R : ℝ}
    (hu : tsupport u ⊆ {p | √(1 + R ^ 2) < √(1 + p.1 ^ 2)}) (p : ℝ × N) (hp : |p.1| ≤ R) :
    u p = 0 := image_eq_zero_of_notMem_tsupport fun hp' => by
  have h1 : p.1 ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
  exact (Real.sqrt_le_sqrt (by linarith)).not_gt (hu hp')

variable [IsManifold I ∞ N] [CompactSpace N]

/-- The exhaustion of a cylinder by the times. -/
private theorem isExhaustion_sqrt (T : MetricFrame I N n) :
    IsExhaustion T.cylinder.frame fun p : ℝ × N => √(1 + p.1 ^ 2) := by
  have h0 (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
  have h : ContDiff ℝ ∞ fun t : ℝ => √(1 + t ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt h0
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × N => √(1 + p.1 ^ 2) :=
    h.contMDiff.comp contMDiff_fst
  refine ⟨hm, fun R => ?_, 1, fun p i => ?_⟩
  · refine ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ).of_isClosed_subset
      (isClosed_le hm.continuous continuous_const) fun p hp => ⟨abs_le.1 ?_, mem_univ _⟩
    exact (Real.abs_le_sqrt (by linarith)).trans hp
  · have hd := hm.mdifferentiableAt (x := p) (by simp)
    refine Fin.cases ?_ (fun i => ?_) i
    · have h1 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (2 * p.1 / (2 * √(1 + p.1 ^ 2))) p.1 :=
        HasDerivAt.sqrt (by simpa using ((hasDerivAt_id p.1).pow 2).const_add 1) (h0 _)
      have h2 : 0 < √(1 + p.1 ^ 2) := by positivity
      rw [show frameDeriv T.cylinder.frame 0 (fun p : ℝ × N => √(1 + p.1 ^ 2)) p = _ from
        (frameDeriv_cylinderFrame_zero hd).trans h1.deriv, mul_div_mul_left _ _ two_ne_zero,
        abs_div, abs_of_pos h2, div_le_one h2]
      exact Real.abs_le_sqrt (by linarith)
    · have h1 : frameDeriv T.frame i (fun _ : N => √(1 + p.1 ^ 2)) p.2 = 0 :=
        frameDeriv_fun_const _ _ _ _
      exact (congrArg abs ((frameDeriv_cylinderFrame_succ hd i).trans h1)).trans_le (by simp)

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **The adjoint of a slice term** is the one of the adjoint operators. -/
theorem MetricBundle.adjoint_sliceTerm :
    ContinuousLinearMap.adjoint (F.sliceTerm B) = F.sliceTerm (star B) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [← F.sliceEquiv.inner_map_map, ← F.sliceEquiv.inner_map_map f, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm (star B) f, F.coeFn_sliceEquiv_sliceTerm B g]
    with t h1 h2
  rw [h1, h2]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Slice terms of commuting operators commute. -/
private theorem MetricBundle.sliceTerm_comm
    {C : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h : ∀ t v, B t (C t v) = C t (B t v)) (f : Lp V 2 T.cylinder.volume) :
    F.sliceTerm B (F.sliceTerm C f) = F.sliceTerm C (F.sliceTerm B f) := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm B (F.sliceTerm C f),
    F.coeFn_sliceEquiv_sliceTerm C f, F.coeFn_sliceEquiv_sliceTerm C (F.sliceTerm B f),
    F.coeFn_sliceEquiv_sliceTerm B f] with t h2 h3 h4 h5
  rw [h2, h3, h4, h5, h]

/-- Functions of the time are slice terms. -/
private theorem exists_lpSmul_eq [Nonempty N] {θ : ℝ → ℝ}
    (hθ : IsBoundedCutoff T.cylinder.frame fun p : ℝ × N => θ p.1) :
    ∃ C : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
      (∀ t v, C t v = θ t • v) ∧
        ∀ f : Lp V 2 T.cylinder.volume, lpSmul V hθ f = F.sliceTerm C f := by
  obtain ⟨y₀⟩ := ‹Nonempty N›
  obtain ⟨K, hK⟩ := hθ.exists_bound
  have hc : Continuous θ :=
    hθ.contMDiff.continuous.comp (continuous_id.prodMk (continuous_const (y := y₀)))
  let C : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    .ofNormedAddCommGroup (fun t => θ t • ContinuousLinearMap.id ℝ _)
      (hc.smul (continuous_const (y := ContinuousLinearMap.id ℝ (Completion (SmoothSection F))))) K
      fun t => (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left
        ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans (by simpa using (hK (t, y₀)).1))
  refine ⟨C, fun t v => rfl, fun f => ?_⟩
  refine ((F.cylinder.denseRange_jetValue).comp MetricBundle.denseRange_smoothJet
    F.cylinder.jetValue.continuous).induction_on f (isClosed_eq (lpSmul V hθ).continuous
      (F.sliceTerm C).continuous) fun w => ?_
  have hw := MetricBundle.isJet_smoothJet w
  have h1 : lpSmul V hθ (F.cylinder.jetValue (F.cylinder.smoothJet w)) =ᵐ[T.cylinder.volume]
      fun p => θ p.1 • w.1 p := by
    filter_upwards [coeFn_lpSmul hθ (F.cylinder.jetValue (F.cylinder.smoothJet w)), hw.fst_ae_eq]
      with p h1 h2
    exact h1.trans (congrArg _ h2)
  exact MetricBundle.eq_sliceTerm hw.isSmooth hw.fst_ae_eq (.smul hθ.contMDiff hw.isSmooth) h1
    fun t => (Completion.coe_smul (θ t) (hw.isSmooth.path t)).symm

/-- Slice terms commute with the functions of the time. -/
private theorem isLayered_sliceTerm [Nonempty N] :
    IsLayered (e := T.cylinder.frame) (fun p : ℝ × N => √(1 + p.1 ^ 2)) (F.sliceTerm B) := by
  refine ⟨0, fun ψ hψ _ f => ?_⟩
  obtain ⟨C, hC, h⟩ := exists_lpSmul_eq (F := F) (θ := fun t => ψ √(1 + t ^ 2)) hψ
  exact (congrArg (F.sliceTerm B) (h f)).trans ((MetricBundle.sliceTerm_comm (fun t v => by
    rw [hC, hC, map_smul]) f).trans (h _).symm)

/-- The lower bound far out. -/
private theorem mul_norm_jetValue_le_of_isHyperbolic {D : End ℝ (SmoothSection F)}
    {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c R : ℝ} (hc : 0 ≤ c)
    (h₀ : IsHyperbolic D B₀ c) (h₁ : IsHyperbolic D B₁ c) (hR : 1 ≤ R)
    (hB₀ : ∀ t ≤ -R, ‖B t - B₀‖ ≤ c / 2) (hB₁ : ∀ t ≥ R, ‖B t - B₁‖ ≤ c / 2)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u)
    (h0 : ∀ p : ℝ × N, |p.1| ≤ R → u p = 0)
    (hD : Continuous fun t => D (hJ.isSmooth.path t)) {f : Lp V 2 T.cylinder.volume}
    (hf : F.sliceEquiv f =ᵐ[volume] fun t => ((hJ.isSmooth.cylinder_deriv_zero.path t +
      D (hJ.isSmooth.path t) : SmoothSection F) : Completion (SmoothSection F)) +
        B t (hJ.isSmooth.path t)) :
    c / 2 * ‖F.cylinder.jetValue J‖ ≤ ‖f‖ := by
  have h1 := sq_mul_integral_le_of_isHyperbolic B.continuous h₀ h₁ hR hB₀ hB₁
    hJ.isSmooth.hasDerivAt_path hJ.isSmooth.cylinder_deriv_zero.continuous_path hD
    (hJ.isSmooth.hasCompactSupport_path hu) fun t ht => DFunLike.ext _ _ fun y => h0 (t, y) ht
  rw [← PropertyP.norm_sq_eq_integral hf, F.sliceEquiv.norm_map] at h1
  have h2 := PropertyP.norm_sq_eq_integral (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq)
  rw [F.sliceEquiv.norm_map] at h2
  simp only [Completion.norm_coe] at h2
  refine (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg f)
    two_ne_zero).1 ?_
  rw [mul_pow]
  exact (congrArg ((c / 2) ^ 2 * ·) h2).trans_le h1

/-- The slices of the operator `d/dt + D`. -/
private theorem coeFn_sliceEquiv_diracOperator (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) :
    F.sliceEquiv (F.cylinder.diracOperator (cylinderSymbol β) 0 J) =ᵐ[volume] fun t =>
      ((hJ.isSmooth.cylinder_deriv_zero.path t + h.operator (hJ.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) := by
  refine (hJ.isSmooth.cylinder_deriv_zero.add (h.isSmooth_operator_path hJ.isSmooth)
    ).coeFn_sliceEquiv (((h.isTimeOperator hs hcl).ae_eq hJ).trans (.of_forall fun p => ?_))
  exact sub_neg_eq_add _ _

/-- The slices of the sum with a slice term. -/
private theorem coeFn_sliceEquiv_add {J : F.cylinder.jets} {u : ℝ × N → V}
    (hJ : F.cylinder.IsJet J.1 u) {f : Lp V 2 T.cylinder.volume}
    {g : ℝ → Completion (SmoothSection F)} (hf : F.sliceEquiv f =ᵐ[volume] g) :
    F.sliceEquiv (f + F.sliceTerm B (F.cylinder.jetValue J)) =ᵐ[volume] fun t =>
      g t + B t (hJ.isSmooth.path t) := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (F.sliceEquiv f)
      (F.sliceEquiv (F.sliceTerm B (F.cylinder.jetValue J))), hf,
    F.coeFn_sliceEquiv_sliceTerm B (F.cylinder.jetValue J),
    hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq] with t h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3]
  exact congrArg (g t + B t ·) h4

/-- The slices of the formal adjoint of `d/dt + D`. -/
private theorem coeFn_sliceEquiv_formalAdjoint (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) :
    F.sliceEquiv (-F.cylinder.formalAdjoint (cylinderSymbol β) 0 J) =ᵐ[volume] fun t =>
      ((hJ.isSmooth.cylinder_deriv_zero.path t + (-h.operator) (hJ.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) := by
  have hβ (i : Fin n) (p : V) : ContinuousLinearMap.adjoint (β i) p = -β i p :=
    ext_inner_left ℝ fun q => by rw [ContinuousLinearMap.adjoint_inner_right, hs, inner_neg_right]
  refine (hJ.isSmooth.cylinder_deriv_zero.add (h.isSmooth_operator_path hJ.isSmooth).neg
    ).coeFn_sliceEquiv ?_
  rw [MetricBundle.formalAdjoint, map_zero]
  filter_upwards [Lp.coeFn_neg (F.cylinder.diracOperator
      (fun i => -ContinuousLinearMap.adjoint (cylinderSymbol β i)) 0 J), hJ.coeFn_diracOperator
        fun i => -ContinuousLinearMap.adjoint (cylinderSymbol β i)] with p h1 h2
  have h3 (i : Fin n) : F.cylinder.deriv i.succ u p = F.deriv i (hJ.isSmooth.path p.1) p.2 :=
    MetricBundle.cylinder_deriv_succ (hJ.isSmooth.isDiffAt p) i
  have h4 : ContinuousLinearMap.adjoint (.id ℝ V) = .id ℝ V := ContinuousLinearMap.adjoint_id
  rw [h1, Pi.neg_apply, h2, Fin.sum_univ_succ, h.operator_apply, neg_add, cylinderSymbol_zero, h4]
  simp only [cylinderSymbol_succ, neg_apply, hβ, neg_neg, h3, ContinuousLinearMap.id_apply]

/-- The lower bounds for an evolution operator far out. -/
private theorem mul_norm_jetValue_le (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c R : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic h.operator B₀ c) (h₁ : IsHyperbolic h.operator B₁ c) (hR : 1 ≤ R)
    (hB₀ : ∀ t ≤ -R, ‖B t - B₀‖ ≤ c / 2) (hB₁ : ∀ t ≥ R, ‖B t - B₁‖ ≤ c / 2)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u)
    (h0 : ∀ p : ℝ × N, |p.1| ≤ R → u p = 0) : c / 2 * ‖F.cylinder.jetValue J‖ ≤
      ‖F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm B) J‖ := by
  rw [MetricBundle.diracOperator_eq_add]
  exact mul_norm_jetValue_le_of_isHyperbolic hc.le h₀ h₁ hR hB₀ hB₁ hJ hu h0
      (h.isSmooth_operator_path hJ.isSmooth).continuous_path
        (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_diracOperator h hs hcl hJ))

/-- The slice term of a formal adjoint. -/
private theorem neg_formalAdjoint_eq (J : F.cylinder.jets) :
    -F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm B) J =
      -F.cylinder.formalAdjoint (cylinderSymbol β) 0 J +
        F.sliceTerm (-star B) (F.cylinder.jetValue J) := by
  have h1 : F.sliceTerm (-star B) = -ContinuousLinearMap.adjoint (F.sliceTerm B) :=
    (map_neg F.sliceTerm (star B)).trans (congrArg Neg.neg MetricBundle.adjoint_sliceTerm.symm)
  have h2 := MetricBundle.formalAdjoint_eq_add (F' := F.cylinder) (γ := cylinderSymbol β)
    (B := F.sliceTerm B) J
  refine (congrArg Neg.neg h2).trans ((neg_add _ _).trans (congrArg₂ (· + ·) rfl ?_))
  exact (DFunLike.congr_fun h1 (F.cylinder.jetValue J)).symm

/-- The lower bounds for the formal adjoint of an evolution operator far out. -/
private theorem mul_norm_jetValue_le_adjoint (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c R : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic h.operator B₀ c) (h₁ : IsHyperbolic h.operator B₁ c) (hR : 1 ≤ R)
    (hB₀ : ∀ t ≤ -R, ‖B t - B₀‖ ≤ c / 2) (hB₁ : ∀ t ≥ R, ‖B t - B₁‖ ≤ c / 2)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u)
    (h0 : ∀ p : ℝ × N, |p.1| ≤ R → u p = 0) : c / 2 * ‖F.cylinder.jetValue J‖ ≤
      ‖F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm B) J‖ := by
  rw [← norm_neg (F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm B) J),
    neg_formalAdjoint_eq]
  exact mul_norm_jetValue_le_of_isHyperbolic hc.le h₀.neg_adjoint h₁.neg_adjoint hR
      (fun t ht => (norm_neg_star_sub B B₀ t).trans_le (hB₀ t ht))
      (fun t ht => (norm_neg_star_sub B B₁ t).trans_le (hB₁ t ht)) hJ hu
        h0 (h.isSmooth_operator_path hJ.isSmooth).neg.continuous_path
          (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_formalAdjoint h hs hJ))

/-- The evolution operator as an operator of Dirac type. -/
private theorem evolution_eq :
    F.evolution β B = F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm B) := by
  ext1 J
  rw [MetricBundle.diracOperator_eq_add, MetricBundle.evolution, add_apply]
  rfl

/-- **Evolution operators on smooth sections.** -/
theorem IsParallelSymbol.coeFn_sliceEquiv_evolution (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) :
    F.sliceEquiv (F.evolution β B J) =ᵐ[volume] fun t =>
      ((hJ.isSmooth.cylinder_deriv_zero.path t + h.operator (hJ.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) + B t (hJ.isSmooth.path t) := by
  rw [evolution_eq, MetricBundle.diracOperator_eq_add]
  exact coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_diracOperator h hs hcl hJ)

/-- **Evolution operators are Fredholm** if the terms of order zero converge in both directions and
the operators with the limits are bounded below on paths. -/
theorem IsParallelSymbol.isFredholm_evolution [Nonempty N] (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁)) {c : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic h.operator B₀ c) (h₁ : IsHyperbolic h.operator B₁ c) :
    IsFredholm (F.evolution β B) := by
  rw [evolution_eq]
  refine F.exists_isCurvatureBound_cylinder.elim fun K hK =>
    (exists_forall_norm_sub_le_of_tendsto hB₀ hB₁ (half_pos hc)).elim fun R hR => ?_
  exact (h.cylinder.isFredholm (isDiracSymbol_cylinderSymbol hs hcl) hK (isExhaustion_sqrt T) hK
    isLayered_sliceTerm (fun J u hJ hu hs' => (le_inv_mul_iff₀ (half_pos hc)).2
      (mul_norm_jetValue_le h hs hcl hc h₀ h₁ hR.1 hR.2.1 hR.2.2 hJ hu
        (eq_zero_of_tsupport_subset hs'))) fun J u hJ hu hs' => (le_inv_mul_iff₀ (half_pos hc)).2
          (mul_norm_jetValue_le_adjoint h hs hc h₀ h₁ hR.1 hR.2.1 hR.2.2 hJ hu
            (eq_zero_of_tsupport_subset hs'))).1

/-- The lower bound for a term which does not depend on the time. -/
private theorem mul_norm_jetValue_le_of_const {D : End ℝ (SmoothSection F)}
    {B₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c : ℝ} (hc : 0 ≤ c)
    (h₀ : IsHyperbolic D B₀ c) {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u)
    (hu : HasCompactSupport u) (hD : Continuous fun t => D (hJ.isSmooth.path t))
    {f : Lp V 2 T.cylinder.volume}
    (hf : F.sliceEquiv f =ᵐ[volume] fun t => ((hJ.isSmooth.cylinder_deriv_zero.path t +
      D (hJ.isSmooth.path t) : SmoothSection F) : Completion (SmoothSection F)) +
        B₀ (hJ.isSmooth.path t)) : c * ‖F.cylinder.jetValue J‖ ≤ ‖f‖ := by
  obtain ⟨Q, Q', a, b, h⟩ := h₀
  have hQ {Q : End ℝ (SmoothSection F)}
      {A : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      (h : ∀ v : SmoothSection F, A v = Q v) :
      Continuous fun t => (D + Q) (hJ.isSmooth.path t) :=
    hD.add ((Completion.isUniformInducing_coe _).isInducing.continuous_iff.2
      ((A.continuous.comp ((Completion.continuous_coe _).comp hJ.isSmooth.continuous_path)).congr
        fun t => h _))
  have h1 := h.mul_integral_norm_sq_le hJ.isSmooth.hasDerivAt_path
    hJ.isSmooth.cylinder_deriv_zero.continuous_path (hQ a) (hQ b)
    (hJ.isSmooth.hasCompactSupport_path hu)
  have h2 := PropertyP.norm_sq_eq_integral (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq)
  have h3 := PropertyP.norm_sq_eq_integral hf
  rw [F.sliceEquiv.norm_map] at h2 h3
  simp only [Completion.norm_coe, a, ← Completion.coe_add, add_assoc] at h2 h3
  refine (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg f) two_ne_zero).1 ?_
  exact (mul_pow _ _ _).trans_le ((congrArg (c ^ 2 * ·) h2).trans_le (h1.trans_eq h3.symm))

/-- **Evolution operators which do not depend on the time** are isomorphisms if they are bounded
below on paths. -/
theorem IsParallelSymbol.isInvertible_evolution [Nonempty N] (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic h.operator B₀ c) : (F.evolution β (.const ℝ B₀)).IsInvertible := by
  rw [evolution_eq]
  obtain ⟨K, hK⟩ := F.exists_isCurvatureBound_cylinder
  have h1 (J : F.cylinder.jets) (u : ℝ × N → V) (hJ : F.cylinder.IsJet J.1 u)
      (hu : HasCompactSupport u) : c * ‖F.cylinder.jetValue J‖ ≤
        ‖F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm (.const ℝ B₀)) J‖ := by
    rw [MetricBundle.diracOperator_eq_add]
    exact mul_norm_jetValue_le_of_const hc.le h₀ hJ hu
      (h.isSmooth_operator_path hJ.isSmooth).continuous_path
        (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_diracOperator h hs hcl hJ))
  have h2 (J : F.cylinder.jets) (u : ℝ × N → V) (hJ : F.cylinder.IsJet J.1 u)
      (hu : HasCompactSupport u) : c * ‖F.cylinder.jetValue J‖ ≤
        ‖F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm (.const ℝ B₀)) J‖ := by
    rw [← norm_neg (F.cylinder.formalAdjoint _ _ J), neg_formalAdjoint_eq]
    exact mul_norm_jetValue_le_of_const hc.le h₀.neg_adjoint hJ hu
      (h.isSmooth_operator_path hJ.isSmooth).neg.continuous_path
        (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_formalAdjoint h hs hJ))
  exact MetricBundle.isInvertible_diracOperator (h.cylinder.isFredholm
    (isDiracSymbol_cylinderSymbol hs hcl) hK (isExhaustion_sqrt T) hK isLayered_sliceTerm (R := 0)
    (fun J u hJ hu _ => (le_inv_mul_iff₀ hc).2 (h1 J u hJ hu)) fun J u hJ hu _ =>
      (le_inv_mul_iff₀ hc).2 (h2 J u hJ hu)) hc h1 h2

end FurtherProofs.InstantonKnot
