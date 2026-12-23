/-
Exhaustions of Riemannian manifolds with bounded second derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection

/-!
# Exhaustions with bounded second derivatives

On a manifold with a proper smooth function whose first and second derivatives are bounded, there
are functions with compact support which are one on larger and larger pieces, with first and second
derivatives bounded uniformly.

## Main definition

* `FurtherProofs.InstantonKnot.IsSecondExhaustion T τ`: proper functions with bounded first and
  second derivatives.

## Main result

* `FurtherProofs.InstantonKnot.IsSecondExhaustion.exists_cutoffs`: the functions with compact
  support.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (IsExhaustion stepCutoff)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {τ : M → ℝ}

/-- A proper smooth function with bounded first and second derivatives. -/
structure IsSecondExhaustion (T : MetricFrame I M n) (τ : M → ℝ) : Prop
    extends IsExhaustion T.frame τ where
  exists_bound_gradient :
    ∃ C, ∀ x, ‖(trivial T ℝ).forms.gradient ((trivial T ℝ).gradient τ) x‖ ≤ C

/-- The steps have second derivatives with one bound. -/
theorem exists_bound_deriv_deriv_stepCutoff :
    ∃ D : ℝ, ∀ r t, |_root_.deriv (_root_.deriv (stepCutoff r)) t| ≤ D := by
  have hs : ContDiff ℝ ∞ (_root_.deriv (stepCutoff 0)) :=
    (PropertyP.contDiff_stepCutoff 0).iterate_deriv 1
  obtain ⟨D, hD⟩ := (hs.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.deriv (HasCompactSupport.intro isCompact_Icc
      fun t ht => PropertyP.deriv_stepCutoff_eq_zero (r := 0) ht))
  refine ⟨D, fun r t => ?_⟩
  have h : stepCutoff r = fun s => stepCutoff 0 (s - r) := funext fun s => by
    unfold stepCutoff
    ring_nf
  have h1 : _root_.deriv (stepCutoff r) = fun s => _root_.deriv (stepCutoff 0) (s - r) :=
    funext fun s => by rw [h, deriv_comp_sub_const]
  rw [h1, deriv_comp_sub_const]
  exact (Real.norm_eq_abs _).symm.trans_le (hD _)

namespace IsSecondExhaustion

/-- **Functions with compact support** which are one on larger and larger pieces, bounded with their
first and second derivatives. -/
theorem exists_cutoffs [T2Space M] (h : IsSecondExhaustion T τ) :
    ∃ (θ : ℕ → M → ℝ) (C : ℝ), (∀ m, ContMDiff I 𝓘(ℝ) ∞ (θ m)) ∧ (∀ m, HasCompactSupport (θ m)) ∧
      (∀ m x, ‖θ m x‖ ≤ C ∧ ‖(trivial T ℝ).gradient (θ m) x‖ ≤ C ∧
        ‖(trivial T ℝ).forms.gradient ((trivial T ℝ).gradient (θ m)) x‖ ≤ C) ∧
      ∀ K, IsCompact K → ∀ᶠ m in atTop, ∀ x ∈ K, θ m =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨D, hD0, hD⟩ := PropertyP.exists_bound_deriv_stepCutoff
  obtain ⟨D', hD'⟩ := exists_bound_deriv_deriv_stepCutoff
  obtain ⟨B, hB⟩ := h.exists_bound
  obtain ⟨C, hC⟩ := h.exists_bound_gradient
  have hD0' : 0 ≤ D' := (abs_nonneg _).trans (hD' 0 0)
  have hψ (m : ℕ) : ContDiff ℝ ∞ (stepCutoff m) := PropertyP.contDiff_stepCutoff m
  have hψ' (m : ℕ) : ContDiff ℝ ∞ (_root_.deriv (stepCutoff m)) := (hψ m).iterate_deriv 1
  have hB' (x : M) (i : Fin n) : |frameDeriv T.frame i τ x| ≤ |B| := (hB x i).trans (le_abs_self B)
  have hgrad (θ : M → ℝ) (x : M) : (trivial T ℝ).gradient θ x = T.tensorDeriv ℝ θ x 1 := by
    ext i
    rw [T.tensorDeriv_apply, smul_eq_mul, mul_one]
    exact deriv_trivial i θ x
  have hτ (x : M) : ‖(trivial T ℝ).gradient τ x‖ ≤ √n * |B| := by
    rw [hgrad]
    exact ((T.tensorDeriv ℝ τ x).le_of_opNorm_le (T.norm_tensorDeriv_le (abs_nonneg B) (hB' x))
      1).trans_eq (by simp)
  have h1 (m : ℕ) : (trivial T ℝ).gradient (fun x => stepCutoff m (τ x)) = fun x =>
      _root_.deriv (stepCutoff m) (τ x) • (trivial T ℝ).gradient τ x := by
    funext x
    ext i
    refine (deriv_trivial i _ x).trans ((h.frameDeriv_comp ((hψ m).differentiable (by simp)) x
      i).trans (congrArg (_ * ·) (deriv_trivial (T := T) i τ x).symm))
  refine ⟨fun m x => stepCutoff m (τ x), max 1 (max (D * (√n * |B|))
    (D * C + √n * (D' * |B|) * (√n * |B|))), fun m => (hψ m).contMDiff.comp h.contMDiff, fun m =>
      h.hasCompactSupport_comp (r := m + 1) fun t ht => PropertyP.stepCutoff_eq_zero ht,
    fun m x => ⟨?_, ?_, ?_⟩, fun K hK => ?_⟩
  · exact (PropertyP.abs_stepCutoff_le_one _ _).trans (le_max_left _ _)
  · rw [h1, norm_smul]
    exact (mul_le_mul (hD m _) (hτ x) (norm_nonneg _) hD0).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have h2 := gradient_smul (θ := fun x => _root_.deriv (stepCutoff m) (τ x))
      (((hψ' m).contMDiff.comp h.contMDiff).mdifferentiableAt (by simp))
      ((isSmooth_gradient (isSmooth_trivial (T := T).2 h.contMDiff)).isDiffAt x)
    rw [h1, h2]
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    · rw [norm_smul]
      exact mul_le_mul (hD m _) (hC x) (norm_nonneg _) hD0
    · refine (ContinuousLinearMap.le_of_opNorm_le _ (T.norm_tensorDeriv_le (C := D' * |B|) ?_
        fun i => ?_) _).trans (mul_le_mul_of_nonneg_left (hτ x) ?_)
      · exact mul_nonneg hD0' (abs_nonneg B)
      · rw [h.frameDeriv_comp ((hψ' m).differentiable (by simp)), abs_mul]
        exact mul_le_mul (hD' m _) (hB' x i) (abs_nonneg _) hD0'
      · positivity
  · obtain ⟨R, hR⟩ := hK.bddAbove_image h.contMDiff.continuous.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with m hm x hx
    exact h.comp_eventuallyEq_one (r := m) (fun t ht => PropertyP.stepCutoff_eq_one ht)
      ((hR (mem_image_of_mem τ hx)).trans_lt (hN.trans_le (by exact_mod_cast hm)))

end IsSecondExhaustion

end FurtherProofs.InstantonKnot
