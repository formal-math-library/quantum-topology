/-
Exhaustions of framed manifolds with bounded derivatives, and the density of smooth functions with
compact support in `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Jets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Exhaustions with bounded derivatives

A proper function `τ` with bounded derivatives along the frame plays the role of a complete metric:
functions of `τ` cut off jets with control, so that the jets of smooth functions with compact
support are dense in `L²_1`.

## Main definitions

* `FurtherProofs.PropertyP.IsExhaustion`: proper with bounded derivatives along the frame.
* `FurtherProofs.PropertyP.stepCutoff`: the cut-off that falls from one to zero on `[r, r + 1]`.

## Main results

* `FurtherProofs.PropertyP.IsExhaustion.isBoundedCutoff_comp`: functions of `τ` as cut-offs.
* `FurtherProofs.PropertyP.IsExhaustion.exists_cutoffs`: cut-offs of small slope.
* `FurtherProofs.PropertyP.IsExhaustion.induction_on_smooth`: density of smooth functions.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The smooth function which is one up to `r` and zero from `r + 1` on. -/
def stepCutoff (r t : ℝ) : ℝ := Real.smoothTransition (r + 1 - t)

/-- It is smooth. -/
theorem contDiff_stepCutoff (r : ℝ) : ContDiff ℝ ∞ (stepCutoff r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- It is one up to `r`. -/
theorem stepCutoff_eq_one {r t : ℝ} (h : t ≤ r) : stepCutoff r t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- It is zero from `r + 1` on. -/
theorem stepCutoff_eq_zero {r t : ℝ} (h : r + 1 ≤ t) : stepCutoff r t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- It is not negative. -/
theorem stepCutoff_nonneg (r t : ℝ) : 0 ≤ stepCutoff r t := Real.smoothTransition.nonneg _

/-- It is at most one. -/
theorem stepCutoff_le_one (r t : ℝ) : stepCutoff r t ≤ 1 := Real.smoothTransition.le_one _

/-- Its values are at most one in absolute value. -/
theorem abs_stepCutoff_le_one (r t : ℝ) : |stepCutoff r t| ≤ 1 :=
  abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (stepCutoff_nonneg r t), stepCutoff_le_one r t⟩

/-- Its derivative vanishes outside `[r, r + 1]`. -/
theorem deriv_stepCutoff_eq_zero {r t : ℝ} (ht : t ∉ Icc r (r + 1)) :
    deriv (stepCutoff r) t = 0 := by
  rcases lt_or_ge t r with h1 | h1
  · exact (show stepCutoff r =ᶠ[𝓝 t] fun _ => (1 : ℝ) by
      filter_upwards [Iio_mem_nhds h1] with s hs using stepCutoff_eq_one (le_of_lt hs)
      ).deriv_eq.trans (deriv_const _ _)
  · have h2 : r + 1 < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
    exact (show stepCutoff r =ᶠ[𝓝 t] fun _ => (0 : ℝ) by
      filter_upwards [Ioi_mem_nhds h2] with s hs using stepCutoff_eq_zero (le_of_lt hs)
      ).deriv_eq.trans (deriv_const _ _)

/-- Its derivative is bounded, with one bound for all `r`. -/
theorem exists_bound_deriv_stepCutoff : ∃ D : ℝ, 0 ≤ D ∧ ∀ r t, |deriv (stepCutoff r) t| ≤ D := by
  obtain ⟨D, hD⟩ := ((contDiff_stepCutoff 0).continuous_deriv (by simp)
    ).bounded_above_of_compact_support (HasCompactSupport.intro isCompact_Icc
      fun t ht => deriv_stepCutoff_eq_zero (r := 0) ht)
  refine ⟨max D 0, le_max_right _ _, fun r t => ?_⟩
  have h : stepCutoff r = fun s => stepCutoff 0 (s - r) := funext fun s => by
    unfold stepCutoff
    ring_nf
  rw [h, deriv_comp_sub_const]
  exact ((Real.norm_eq_abs _).symm.trans_le (hD _)).trans (le_max_left _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- A proper smooth function with bounded derivatives along the frame. -/
structure IsExhaustion (e : ι → (x : M) → TangentSpace I x) (τ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ τ
  isCompact_le : ∀ R, IsCompact {x | τ x ≤ R}
  exists_bound : ∃ B : ℝ, ∀ x i, |frameDeriv e i τ x| ≤ B

namespace IsExhaustion

/-- A bounded function with bounded derivative of the exhaustion is a cut-off. -/
theorem isBoundedCutoff_comp (h : IsExhaustion e τ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {C : ℝ}
    (hC : ∀ t, |ψ t| ≤ C ∧ |deriv ψ t| ≤ C) : IsBoundedCutoff e fun x => ψ (τ x) := by
  obtain ⟨B, hB⟩ := h.exists_bound
  exact Manifold.isBoundedCutoff_comp h.contMDiff hB hψ hC

/-- The steps as cut-offs. -/
theorem isBoundedCutoff_step (h : IsExhaustion e τ) (r : ℝ) :
    IsBoundedCutoff e fun x => stepCutoff r (τ x) := by
  obtain ⟨D, -, hD⟩ := exists_bound_deriv_stepCutoff
  exact h.isBoundedCutoff_comp (contDiff_stepCutoff r) (C := max D 1) fun t =>
    ⟨(abs_stepCutoff_le_one r t).trans (le_max_right _ _), (hD r t).trans (le_max_left _ _)⟩

/-- The complements of the steps as cut-offs. -/
theorem isBoundedCutoff_one_sub_step (h : IsExhaustion e τ) (r : ℝ) :
    IsBoundedCutoff e fun x => 1 - stepCutoff r (τ x) := by
  obtain ⟨D, -, hD⟩ := exists_bound_deriv_stepCutoff
  exact h.isBoundedCutoff_comp (ψ := fun t => 1 - stepCutoff r t)
    (contDiff_const.sub (contDiff_stepCutoff r)) (C := max D 1) fun t =>
    ⟨(abs_le.2 ⟨by linarith [stepCutoff_le_one r t], by linarith [stepCutoff_nonneg r t]⟩).trans
      (le_max_right _ _), by
      rw [deriv_const_sub, abs_neg]
      exact (hD r t).trans (le_max_left _ _)⟩

/-- The derivative of a function of the exhaustion. -/
theorem frameDeriv_comp (h : IsExhaustion e τ) {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (x : M)
    (i : ι) : frameDeriv e i (fun y => ψ (τ y)) x = deriv ψ (τ x) * frameDeriv e i τ x := by
  have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr (hψ (τ x)).hasFDerivAt).comp x
    (h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
  have h2 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1
  refine h2.trans ?_
  change fderiv ℝ ψ (τ x) (frameDeriv e i τ x) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- **Cut-offs of small slope**: functions with compact support, between zero and one, which are
one on larger and larger pieces, with derivatives tending to zero uniformly. -/
theorem exists_cutoffs (h : IsExhaustion e τ) :
    ∃ (ψ : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ n t, |ψ n t| ≤ 1 ∧ |deriv (ψ n) t| ≤ C) ∧
      (∀ n, IsBoundedCutoff e fun x => ψ n (τ x)) ∧
      (∀ n x, |ψ n (τ x)| ≤ 1 ∧ ∀ i, |frameDeriv e i (fun y => ψ n (τ y)) x| ≤ C / (n + 1)) ∧
      (∀ (n : ℕ) t, 2 * (n + 1 : ℝ) ≤ t → ψ n t = 0) ∧
      ∀ (n : ℕ) t, t ≤ (n + 1 : ℝ) → ψ n t = 1 := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  obtain ⟨B, hB⟩ := h.exists_bound
  set ψ : ℕ → ℝ → ℝ := fun n t => stepCutoff 1 ((n + 1 : ℝ)⁻¹ * t)
  have hn0 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hψ : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n =>
    (contDiff_stepCutoff 1).comp (contDiff_const.mul contDiff_id)
  have hder : ∀ n t, |deriv (ψ n) t| ≤ (n + 1 : ℝ)⁻¹ * D := fun n t => by
    simp only [ψ]
    rw [deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (hn0 n))]
    exact mul_le_mul_of_nonneg_left (hD _ _) (inv_pos.2 (hn0 n)).le
  have hle : ∀ n : ℕ, (n + 1 : ℝ)⁻¹ ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have hder' : ∀ n t, |deriv (ψ n) t| ≤ D := fun n t =>
    (hder n t).trans (mul_le_of_le_one_left hD0 (hle n))
  refine ⟨ψ, max D (D * |B|), hD0.trans (le_max_left _ _), hψ, fun n t =>
    ⟨abs_stepCutoff_le_one _ _, (hder' n t).trans (le_max_left _ _)⟩, fun n =>
    h.isBoundedCutoff_comp (hψ n) (C := max D 1) fun t =>
      ⟨(abs_stepCutoff_le_one _ _).trans (le_max_right _ _), (hder' n t).trans (le_max_left _ _)⟩,
    fun n x => ⟨abs_stepCutoff_le_one _ _, fun i => ?_⟩, fun n t ht => stepCutoff_eq_zero ?_,
    fun n t ht => stepCutoff_eq_one ?_⟩
  · rw [h.frameDeriv_comp ((hψ n).differentiable (by simp)), abs_mul, div_eq_inv_mul]
    refine (mul_le_mul (hder n _) ((hB x i).trans (le_abs_self B)) (abs_nonneg _)
      (by have := inv_pos.2 (hn0 n); positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_pos.2 (hn0 n)).le
  · rw [le_inv_mul_iff₀ (hn0 n)]
    linarith
  · rw [inv_mul_le_iff₀ (hn0 n), mul_one]
    exact ht

/-- The support of a function of the exhaustion that vanishes from `r` on is compact. -/
theorem hasCompactSupport_comp [T2Space M] (h : IsExhaustion e τ) {ψ : ℝ → ℝ} {r : ℝ}
    (hψ : ∀ t, r ≤ t → ψ t = 0) : HasCompactSupport fun x => ψ (τ x) :=
  HasCompactSupport.intro (h.isCompact_le r) fun _ hx => hψ _ (le_of_lt (not_le.1 hx))

/-- A function of the exhaustion that is one up to `r` is one near a point below `r`. -/
theorem comp_eventuallyEq_one (h : IsExhaustion e τ) {ψ : ℝ → ℝ} {r : ℝ}
    (hψ : ∀ t, t ≤ r → ψ t = 1) {x : M} (hx : τ x < r) :
    (fun y => ψ (τ y)) =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(isOpen_Iio.preimage h.contMDiff.continuous).mem_nhds hx] with y hy
    using hψ _ (le_of_lt hy)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [Fintype ι]
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [T2Space M] [SigmaCompactSpace M]

/-- **Density of smooth functions with compact support.**  A closed property of their jets holds
for all jets of class `L²_1`. -/
theorem induction_on_smooth (h : IsExhaustion e τ) {P : ↥(frameSobolevJets V he) → Prop}
    (hP : IsClosed {J | P J})
    (hs : ∀ (J : ↥(frameSobolevJets V he)) (w : M → V), ContMDiff I 𝓘(ℝ, V) ∞ w →
      HasCompactSupport w →
      (∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)) → P J)
    (J : ↥(frameSobolevJets V he)) : P J := by
  obtain ⟨ψ, C, hC, hψ, -, hc, hb, h0, h1⟩ := h.exists_cutoffs
  have hlim : Tendsto (fun n => jetSmul he (hc n) J) atTop (𝓝 J) :=
    tendsto_jetSmul hc (C := C) (fun n x => ⟨(hb n x).1, fun i => ((hb n x).2 i).trans
      (div_le_self hC (by linarith [n.cast_nonneg (α := ℝ)]))⟩) (fun x => by
        obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
        filter_upwards [eventually_ge_atTop N] with n hn
        exact h.comp_eventuallyEq_one (h1 n)
          (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn))) J
  refine hP.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hmem : jetSmul he (hc n) J ∈ supportedJets V he {x | τ x ≤ 2 * (n + 1 : ℝ)} :=
    jetSmul_mem_supportedJets (hc n) (fun x hx => by
      filter_upwards [(isOpen_Ioi.preimage h.contMDiff.continuous).mem_nhds
        (show 2 * (n + 1 : ℝ) < τ x from not_le.1 hx)] with y hy using h0 n _ (le_of_lt hy)) J
  obtain ⟨Jn, w, hw, hwc, -, hJw, hJn⟩ :=
    exists_seq_smooth_tendsto isOpen_univ (h.isCompact_le _) (subset_univ _) hmem
  exact hP.mem_of_tendsto hJn (Eventually.of_forall fun m => hs _ _ (hw m) (hwc m) (hJw m))

end IsExhaustion

end FurtherProofs.PropertyP
