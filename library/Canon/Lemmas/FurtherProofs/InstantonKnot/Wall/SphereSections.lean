/-
The holomorphic sections of the line bundle of degree one over the sphere.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Sphere
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Sections over the sphere

The projections of the vectors of `ℂ²` to the lines are sections of the tautological line bundle
which solve a Cauchy-Riemann equation.  There are no other solutions: in an affine coordinate the
quotient of two solutions is an entire function of linear growth.

## Main results

* `FurtherProofs.InstantonKnot.exists_hopfLine_sections`: the solutions are a complex plane.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold Metric Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An entire function of linear growth is affine. -/
private theorem exists_eq_add_mul {G : ℂ → ℂ} (hG : Differentiable ℂ G) {C : ℝ}
    (h : ∀ z, ‖G z‖ ≤ C * √(1 + ‖z‖ ^ 2)) : ∃ b, ∀ z, G z = G 0 + z * b := by
  have h1 : Differentiable ℂ (dslope G 0) := fun z =>
    ((Complex.differentiableOn_dslope univ_mem).2 hG.differentiableOn).differentiableAt univ_mem
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    h1.continuous.continuousOn
  have h2 (z : ℂ) : ‖dslope G 0 z‖ ≤ max K (3 * C) := by
    rcases le_total ‖z‖ 1 with hz | hz
    · exact (hK z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have hz0 : 0 < ‖z‖ := one_pos.trans_le hz
    rw [dslope_of_ne _ (norm_pos_iff.1 hz0), slope_def_field, sub_zero, norm_div,
      div_le_iff₀ hz0]
    have h3 : √(1 + ‖z‖ ^ 2) ≤ 2 * ‖z‖ := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h4 := h 0
    have h5 := norm_sub_le (G z) (G 0)
    simp at h4
    nlinarith [h z, mul_le_mul_of_nonneg_left h3 hC]
  refine ⟨dslope G 0 0, fun z => ?_⟩
  have h3 := sub_smul_dslope G 0 z
  rw [sub_zero, smul_eq_mul, h1.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨_, forall_mem_range.2 h2⟩) z 0] at h3
  rw [h3, add_sub_cancel]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The sections of a line bundle may be multiplied by complex functions. -/
theorem LineBundle.isParallelPairing_mul {n : ℕ} {T : MetricFrame I M n} (L : LineBundle T) :
    IsParallelPairing (.trivial T ℂ) L.toMetricBundle L.toMetricBundle (LinearMap.mul ℝ ℂ) where
  turn _ _ _ := mul_left_comm _ _ _
  form _ i p q := by
    simp [LineBundle.toMetricBundle]
    ring

variable {T : MetricFrame I M 2} {L : LineBundle T} {φ : ℂ → M} {z c : ℂ} {f g : M → ℂ}

/-- The conjugate of the quotient of two solutions of the Cauchy-Riemann equation is a holomorphic
function of a coordinate. -/
private theorem LineBundle.differentiableAt_conj_div (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) I φ z)
    (hφ' : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I φ z w =
      (c * w).re • T.frame 0 (φ z) + (c * w).im • T.frame 1 (φ z))
    (hf : L.toMetricBundle.IsSmooth f)
    (hf' : L.toMetricBundle.deriv 0 f (φ z) = Complex.I * L.toMetricBundle.deriv 1 f (φ z))
    (hg : L.toMetricBundle.IsSmooth g)
    (hg' : L.toMetricBundle.deriv 0 g (φ z) = Complex.I * L.toMetricBundle.deriv 1 g (φ z))
    (h0 : f (φ z) ≠ 0) : DifferentiableAt ℂ (fun z => conj (g (φ z) / f (φ z))) z := by
  set k := T.index (φ z)
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => g y / f y) (φ z) := by
    have h2 : L.toMetricBundle.read k f (φ z) ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _) h0
    have h3 : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.1 * p.2⁻¹)
        (L.toMetricBundle.read k g (φ z), L.toMetricBundle.read k f (φ z)) :=
      (differentiableAt_fst (𝕜 := ℝ)).mul ((differentiableAt_snd (𝕜 := ℝ)).inv h2)
    have h4 := h3.comp_mdifferentiableAt (f := fun y => (L.toMetricBundle.read k g y,
      L.toMetricBundle.read k f y)) ((hg.isDiffAt (φ z)).prodMk_space (hf.isDiffAt (φ z)))
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact (mul_div_mul_left _ _ (Circle.coe_ne_zero (L.phase k y))).symm.trans (div_eq_mul_inv _ _)
  have h2 (i : Fin 2) : L.toMetricBundle.deriv i g (φ z) =
      frameDeriv T.frame i (fun y => g y / f y) (φ z) * f (φ z) +
        g (φ z) / f (φ z) * L.toMetricBundle.deriv i f (φ z) := by
    have h3 := L.isParallelPairing_mul.deriv h1 (hf.isDiffAt (φ z)) i
    rw [MetricBundle.deriv_trivial] at h3
    refine (MetricBundle.deriv_congr_of_eventuallyEq ?_ i).trans h3
    have h4 := hf.continuous_norm.continuousAt.eventually_ne (norm_ne_zero_iff.2 h0)
    filter_upwards [h4] with y hy
    exact (div_mul_cancel₀ _ (norm_ne_zero_iff.1 hy)).symm
  set A := frameDeriv T.frame 1 (fun y => g y / f y) (φ z)
  have h3 : frameDeriv T.frame 0 (fun y => g y / f y) (φ z) = Complex.I * A := by
    have h4 := hg'
    rw [h2, h2, hf'] at h4
    exact mul_right_cancel₀ h0 (by linear_combination h4)
  have h4 := (h1.comp z hφ).differentiableAt.hasFDerivAt
  have h5 (w : ℂ) : fderiv ℝ ((fun y => g y / f y) ∘ φ) z w = Complex.I * A * conj (c * w) := by
    have h6 := congrArg (fun L => L w) (mfderiv_comp z h1 hφ)
    rw [mfderiv_eq_fderiv] at h6
    refine h6.trans ((congrArg (mfderiv I 𝓘(ℝ, ℂ) (fun y => g y / f y) (φ z)) (hφ' w)).trans ?_)
    refine (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)).trans ?_)
    refine (congrArg (fun a : ℂ => (c * w).re • a + (c * w).im • A) h3).trans ?_
    rw [Complex.real_smul, Complex.real_smul]
    nth_rw 3 [← Complex.re_add_im (c * w)]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (c * w).im * A * Complex.I_sq
  refine (hasFDerivAt_of_restrictScalars ℝ
    (f' := ContinuousLinearMap.toSpanSingleton ℂ (-Complex.I * conj A * c))
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z h4)
      (ContinuousLinearMap.ext fun w => ?_)).differentiableAt
  refine Eq.trans ?_ (congrArg conj (h5 w)).symm
  simp
  ring

end

/-- **The solutions of the Cauchy-Riemann equation** on the line bundle are a complex plane. -/
theorem exists_hopfLine_sections : ∃ f : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
    LinearIndependent ℂ f ∧ (∀ i, hopfLine.toMetricBundle.IsSmooth (f i) ∧
      ∀ x, hopfLine.toMetricBundle.deriv 0 (f i) x =
        Complex.I * hopfLine.toMetricBundle.deriv 1 (f i) x) ∧
    ∀ g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ, hopfLine.toMetricBundle.IsSmooth g →
      (∀ x, hopfLine.toMetricBundle.deriv 0 g x =
        Complex.I * hopfLine.toMetricBundle.deriv 1 g x) → g ∈ Submodule.span ℂ (range f) := by
  obtain ⟨φ, c, f, hφ, hd, -, hφ', hf, hf'⟩ := exists_hopfCoordinate
  have hs (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hf0 (z : ℂ) : f 0 (φ z) ≠ 0 := fun h => by
    have h1 := (hf' z).1
    rw [h, norm_zero] at h1
    exact (inv_pos.2 (hs z)).ne h1
  refine ⟨f, Fintype.linearIndependent_iff.2 fun s hs => ?_, hf, fun g hg hg' => ?_⟩
  · have h1 (z : ℂ) : s 0 + s 1 * conj z = 0 := by
      have h2 := congrFun hs (φ z)
      rw [Fin.sum_univ_two] at h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hf' z).2, Pi.zero_apply] at h2
      exact mul_right_cancel₀ (hf0 z) (by linear_combination h2)
    have h2 := h1 0
    have h3 := h1 1
    simp only [map_zero, mul_zero, add_zero] at h2
    simp only [h2, map_one, mul_one, zero_add] at h3
    exact Fin.forall_fin_two.2 ⟨h2, h3⟩
  have hG : Differentiable ℂ fun z => conj (g (φ z) / f 0 (φ z)) := fun z =>
    LineBundle.differentiableAt_conj_div (hφ.mdifferentiable (by simp) z) (hφ' z) (hf 0).1
      ((hf 0).2 _) hg (hg' _) (hf0 z)
  obtain ⟨C, hC⟩ := (isCompact_range hg.continuous_norm).bddAbove
  obtain ⟨b, hb⟩ := exists_eq_add_mul hG (C := C) fun z => by
    rw [RCLike.norm_conj, norm_div, (hf' z).1, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (hC (mem_range_self _)) (hs z).le
  set a := conj (g (φ 0) / f 0 (φ 0))
  have h1 (a : ℂ) (i : Fin 2) : hopfLine.toMetricBundle.IsSmooth fun y => a * f i y :=
    hopfLine.isParallelPairing_mul.isSmooth (MetricBundle.isSmooth_trivial.2 contMDiff_const)
      (hf i).1
  have h2 := hg.add ((h1 (-conj a) 0).add (h1 (-conj b) 1))
  have h3 : (fun y => ‖g y + (-conj a * f 0 y + -conj b * f 1 y)‖) = fun _ => 0 := by
    refine hd.equalizer h2.continuous_norm continuous_const (funext fun z => norm_eq_zero.2 ?_)
    have h4 := congrArg conj (hb z)
    rw [Complex.conj_conj, div_eq_iff (hf0 z), map_add, map_mul] at h4
    rw [h4, (hf' z).2]
    ring
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨![conj a, conj b], funext fun y => ?_⟩
  have h4 := norm_eq_zero.1 (congrFun h3 y)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination -h4

end FurtherProofs.InstantonKnot
