/-
Cut-offs and exhaustions of Riemannian orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion

/-!
# Cut-offs and exhaustions of orbifolds

Sections are cut off by smooth functions which are bounded with their derivatives.  A proper
function with bounded derivatives plays the role of a complete metric: functions of it are cut-offs
of small slope.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsBoundedCutoff`: smooth, bounded, with bounded derivatives.
* `FurtherProofs.Orbifold.MetricFrame.IsExhaustion`: smooth and proper, with bounded derivatives.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isBoundedCutoff_of_hasCompactSupport`: smooth functions
  with compact support are cut-offs.
* `FurtherProofs.Orbifold.MetricFrame.IsExhaustion.exists_cutoffs`: cut-offs of small slope.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open PropertyP (abs_stepCutoff_le_one contDiff_stepCutoff exists_bound_deriv_stepCutoff stepCutoff
  stepCutoff_eq_one stepCutoff_eq_zero stepCutoff_le_one stepCutoff_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {θ τ : X → ℝ}

/-- The covariant derivatives of a smooth section are bounded on compact sets. -/
theorem MetricBundle.IsSmooth.exists_norm_deriv_le [I.Boundaryless] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {f : X → V} (hf : F.IsSmooth f) {K : Set X} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ∀ j, ‖F.deriv j f x‖ ≤ C := by
  have h1 : Continuous fun x => ∑ j, ‖F.deriv j f x‖ ^ 2 := by
    refine (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 ?_
    refine (InstantonKnot.MetricBundle.IsSmooth.continuous_sum_sq_norm_deriv hf).congr fun y => ?_
    simp only [← hf.deriv_comp_proj]
    rfl
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨√C, fun x hx j => Real.le_sqrt_of_sq_le (le_trans ?_ ((le_abs_self _).trans (hC x hx)))⟩
  exact Finset.single_le_sum (f := fun j => ‖F.deriv j f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

/-- The derivative of a function of a smooth function along the frame. -/
theorem MetricFrame.frameDeriv_fun_comp (T : MetricFrame I X n) (hτ : IsSmoothFunction I τ) {x : X}
    {ψ : ℝ → ℝ} (hψ : DifferentiableAt ℝ ψ (τ x)) (i : Fin n) :
    T.frameDeriv i (fun y => ψ (τ y)) x = deriv ψ (τ x) * T.frameDeriv i τ x := by
  have h0 : (τ ∘ proj) (lift x : Cover I X) = τ x := congrArg τ (proj_lift x)
  have h1 := ((hasMFDerivAt_iff_hasFDerivAt.2 (h0 ▸ hψ).hasDerivAt.hasFDerivAt).comp (lift x)
    (ContMDiff.mdifferentiable hτ (by simp) _).hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I (lift x : Cover I X) →L[ℝ] ℝ =>
    L (T.cover.frame i (lift x))) h1).trans ?_
  show T.frameDeriv i τ x • deriv ψ ((τ ∘ proj) (lift x : Cover I X)) = _
  rw [h0, smul_eq_mul, mul_comm]

/-- A smooth function, bounded with its derivatives along the frame. -/
structure MetricFrame.IsBoundedCutoff (T : MetricFrame I X n) (θ : X → ℝ) : Prop where
  contMDiff : IsSmoothFunction I θ
  exists_bound : ∃ C, ∀ x, |θ x| ≤ C ∧ ∀ i, |T.frameDeriv i θ x| ≤ C

/-- Smooth functions with compact support are bounded with their derivatives. -/
theorem MetricBundle.isBoundedCutoff_of_hasCompactSupport [I.Boundaryless] (T : MetricFrame I X n)
    (hθ : IsSmoothFunction I θ) (hc : HasCompactSupport θ) : T.IsBoundedCutoff θ := by
  obtain ⟨B, hB⟩ := hθ.continuous.bounded_above_of_compact_support hc
  obtain ⟨C, hC⟩ := ((isSmooth_trivial (T := T)).2 hθ).exists_norm_deriv_le hc
  refine ⟨hθ, max B (max C 0), fun x => ⟨(hB x).trans (le_max_left _ _), fun i => ?_⟩⟩
  refine le_trans ?_ (le_max_right _ _)
  rw [← deriv_trivial]
  by_cases hx : x ∈ tsupport θ
  · exact (hC x hx i).trans (le_max_left _ _)
  · have h1 : (lift x : Cover I X) ∉ tsupport (θ ∘ proj) := fun h => hx <| by
      have h2 := tsupport_comp_subset_preimage θ continuous_proj h
      rwa [mem_preimage, proj_lift] at h2
    have h2 := InstantonKnot.MetricBundle.deriv_eq_zero_of_notMem_tsupport
      (F := (trivial T ℝ).cover) i h1
    exact (abs_eq_zero.2 h2).trans_le (le_max_right _ _)

/-- A proper smooth function with bounded derivatives along the frame. -/
structure MetricFrame.IsExhaustion (T : MetricFrame I X n) (τ : X → ℝ) : Prop where
  contMDiff : IsSmoothFunction I τ
  isCompact_le (R : ℝ) : IsCompact {x | τ x ≤ R}
  exists_bound : ∃ B : ℝ, ∀ x i, |T.frameDeriv i τ x| ≤ B

namespace MetricFrame.IsExhaustion

variable (h : T.IsExhaustion τ)
include h

/-- The derivative of a function of the exhaustion. -/
theorem frameDeriv_comp {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (x : X) (i : Fin n) :
    T.frameDeriv i (fun y => ψ (τ y)) x = deriv ψ (τ x) * T.frameDeriv i τ x :=
  T.frameDeriv_fun_comp h.contMDiff (hψ _) i

/-- A bounded function with bounded derivative of the exhaustion is a cut-off. -/
theorem isBoundedCutoff_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {C : ℝ}
    (hC : ∀ t, |ψ t| ≤ C ∧ |deriv ψ t| ≤ C) : T.IsBoundedCutoff fun x => ψ (τ x) := by
  obtain ⟨B, hB⟩ := h.exists_bound
  refine ⟨hψ.comp_contMDiff h.contMDiff, max C (C * B), fun x =>
    ⟨(hC _).1.trans (le_max_left _ _), fun i => ?_⟩⟩
  rw [h.frameDeriv_comp (hψ.differentiable (by simp)), abs_mul]
  exact (mul_le_mul (hC _).2 (hB x i) (abs_nonneg _) ((abs_nonneg _).trans (hC 0).1)).trans
    (le_max_right _ _)

/-- The steps as cut-offs. -/
theorem isBoundedCutoff_step (r : ℝ) : T.IsBoundedCutoff fun x => stepCutoff r (τ x) := by
  obtain ⟨D, -, hD⟩ := exists_bound_deriv_stepCutoff
  exact h.isBoundedCutoff_comp (contDiff_stepCutoff r) (C := max D 1) fun t =>
    ⟨(abs_stepCutoff_le_one r t).trans (le_max_right _ _), (hD r t).trans (le_max_left _ _)⟩

/-- The complements of the steps as cut-offs. -/
theorem isBoundedCutoff_one_sub_step (r : ℝ) :
    T.IsBoundedCutoff fun x => 1 - stepCutoff r (τ x) := by
  obtain ⟨D, -, hD⟩ := exists_bound_deriv_stepCutoff
  exact h.isBoundedCutoff_comp (ψ := fun t => 1 - stepCutoff r t)
    (contDiff_const.sub (contDiff_stepCutoff r)) (C := max D 1) fun t =>
    ⟨(abs_le.2 ⟨by linarith [stepCutoff_le_one r t], by linarith [stepCutoff_nonneg r t]⟩).trans
      (le_max_right _ _), by
      rw [deriv_const_sub, abs_neg]
      exact (hD r t).trans (le_max_left _ _)⟩

/-- **Cut-offs of small slope**: functions with compact support, between zero and one, which are
one on larger and larger pieces, with derivatives tending to zero uniformly. -/
theorem exists_cutoffs : ∃ (ψ : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ k, ContDiff ℝ ∞ (ψ k)) ∧
    (∀ k t, |ψ k t| ≤ 1 ∧ |deriv (ψ k) t| ≤ C) ∧ (∀ k, T.IsBoundedCutoff fun x => ψ k (τ x)) ∧
    (∀ k x, |ψ k (τ x)| ≤ 1 ∧ ∀ i, |T.frameDeriv i (fun y => ψ k (τ y)) x| ≤ C / (k + 1)) ∧
    (∀ (k : ℕ) t, 2 * (k + 1 : ℝ) ≤ t → ψ k t = 0) ∧
    ∀ (k : ℕ) t, t ≤ (k + 1 : ℝ) → ψ k t = 1 := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  obtain ⟨B, hB⟩ := h.exists_bound
  set ψ : ℕ → ℝ → ℝ := fun k t => stepCutoff 1 ((k + 1 : ℝ)⁻¹ * t)
  have hk0 (k : ℕ) : (0 : ℝ) < k + 1 := by positivity
  have hψ (k) : ContDiff ℝ ∞ (ψ k) :=
    (contDiff_stepCutoff 1).comp (contDiff_const.mul contDiff_id)
  have hder (k t) : |deriv (ψ k) t| ≤ (k + 1 : ℝ)⁻¹ * D := by
    simp only [ψ]
    rw [deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (hk0 k))]
    exact mul_le_mul_of_nonneg_left (hD _ _) (inv_pos.2 (hk0 k)).le
  have hder' (k t) : |deriv (ψ k) t| ≤ D := (hder k t).trans
    (mul_le_of_le_one_left hD0 (inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])))
  refine ⟨ψ, max D (D * |B|), hD0.trans (le_max_left _ _), hψ, fun k t =>
    ⟨abs_stepCutoff_le_one _ _, (hder' k t).trans (le_max_left _ _)⟩, fun k =>
    h.isBoundedCutoff_comp (hψ k) (C := max D 1) fun t =>
      ⟨(abs_stepCutoff_le_one _ _).trans (le_max_right _ _), (hder' k t).trans (le_max_left _ _)⟩,
    fun k x => ⟨abs_stepCutoff_le_one _ _, fun i => ?_⟩, fun k t ht => stepCutoff_eq_zero ?_,
    fun k t ht => stepCutoff_eq_one ?_⟩
  · rw [h.frameDeriv_comp ((hψ k).differentiable (by simp)), abs_mul, div_eq_inv_mul]
    refine (mul_le_mul (hder k _) ((hB x i).trans (le_abs_self B)) (abs_nonneg _)
      (by have := inv_pos.2 (hk0 k); positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_pos.2 (hk0 k)).le
  · rw [le_inv_mul_iff₀ (hk0 k)]
    linarith
  · rw [inv_mul_le_iff₀ (hk0 k), mul_one]
    exact ht

/-- The support of a function of the exhaustion that vanishes from `r` on is compact. -/
theorem hasCompactSupport_comp [T2Space X] {ψ : ℝ → ℝ} {r : ℝ} (hψ : ∀ t, r ≤ t → ψ t = 0) :
    HasCompactSupport fun x => ψ (τ x) :=
  HasCompactSupport.intro (h.isCompact_le r) fun _ hx => hψ _ (le_of_lt (not_le.1 hx))

/-- A function of the exhaustion that is one up to `r` is one near a point below `r`. -/
theorem comp_eventuallyEq_one {ψ : ℝ → ℝ} {r : ℝ} (hψ : ∀ t, t ≤ r → ψ t = 1) {x : X}
    (hx : τ x < r) : (fun y => ψ (τ y)) =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(isOpen_Iio.preimage h.contMDiff.continuous).mem_nhds hx] with y hy
    using hψ _ (le_of_lt hy)

end MetricFrame.IsExhaustion

end FurtherProofs.Orbifold
