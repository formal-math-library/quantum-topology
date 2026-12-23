/-
The length of a section over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# The inequality of Kato over orbifolds

The length of a smooth section changes at most as fast as the section, for every connection which
preserves lengths.  It need not be smooth, but it is a limit of smooth functions which change at
most as fast.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_seq_tendsto_norm_of_sq`: the functions.
* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.abs_frameDeriv_norm_sq_le`: the change of the
  length.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **The inequality of Kato**: the length of a function with smooth square of the length is a limit
of smooth functions which change at most as fast as the length. -/
theorem MetricFrame.exists_seq_tendsto_norm_of_sq {V : Type*} [NormedAddCommGroup V] {w : X → V}
    (hw : IsSmoothFunction I fun x => ‖w x‖ ^ 2) {g : Fin n → X → ℝ}
    (hg : ∀ i x, |T.frameDeriv i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x|) :
    ∃ f : ℕ → X → ℝ, (∀ m, IsSmoothFunction I (f m)) ∧ (∀ m x, |f m x| ≤ ‖w x‖) ∧
      (∀ m i x, |T.frameDeriv i (f m) x| ≤ |g i x|) ∧
      ∀ x, Tendsto (fun m => f m x) atTop (𝓝 ‖w x‖) := by
  have hε (m : ℕ) : (0 : ℝ) < 1 / (m + 1) := Nat.one_div_pos_of_nat
  have hpos (m : ℕ) (x : X) : 0 < ‖w x‖ ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2 := by positivity
  have hd (m : ℕ) (x : X) : ContDiffAt ℝ ∞ (fun s : ℝ => √(s + (1 / (m + 1)) ^ 2) - 1 / (m + 1))
      (‖w x‖ ^ 2) :=
    ((contDiffAt_id.add contDiffAt_const).sqrt (hpos m x).ne').sub contDiffAt_const
  have hd' (m : ℕ) (x : X) : HasDerivAt (fun s : ℝ => √(s + (1 / (m + 1)) ^ 2) - 1 / (m + 1))
      (1 / (2 * √(‖w x‖ ^ 2 + (1 / (m + 1)) ^ 2))) (‖w x‖ ^ 2) :=
    (((hasDerivAt_id (‖w x‖ ^ 2)).add_const _).sqrt (hpos m x).ne').sub_const _
  have hle (m : ℕ) (x : X) : ‖w x‖ ≤ √(‖w x‖ ^ 2 + (1 / (m + 1)) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨fun m x => √(‖w x‖ ^ 2 + (1 / (m + 1)) ^ 2) - 1 / (m + 1), fun m y => ?_, fun m x => ?_,
    fun m i x => ?_, fun x => ?_⟩
  · exact (hd m (OrbifoldSpace.proj y)).comp_contMDiffAt
      (f := (fun x => ‖w x‖ ^ 2) ∘ OrbifoldSpace.proj) (hw y)
  · have h1 : 1 / ((m : ℝ) + 1) ≤ √(‖w x‖ ^ 2 + (1 / (m + 1)) ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have h2 : √(‖w x‖ ^ 2 + (1 / (m + 1)) ^ 2) ≤ ‖w x‖ + 1 / (m + 1) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (w x), hε m]⟩
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    linarith
  · rw [T.frameDeriv_comp_real i (hd' m x).differentiableAt (hw.isDiffFunctionAt x),
      (hd' m x).deriv, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
    refine (div_le_div_of_nonneg_right (hg i x)
      (by positivity)).trans ?_
    rw [div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 (hpos m x)))]
    nlinarith [hle m x, abs_nonneg (g i x)]
  · have h : Continuous fun ε : ℝ => √(‖w x‖ ^ 2 + ε ^ 2) - ε := by fun_prop
    have h1 := (h.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg (w x))] using h1

namespace MetricBundle.IsSmooth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : X → V}

/-- The square of the length of a smooth section is smooth. -/
theorem contMDiff_norm_sq (hw : F.IsSmooth w) : IsSmoothFunction I fun x => ‖w x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using hw.contMDiff_inner hw

/-- The square of the length changes at most as fast as the section in its own direction. -/
theorem abs_frameDeriv_norm_sq_le (hw : F.IsSmooth w) {g : Fin n → X → ℝ}
    (hg : ∀ i x, |⟪w x, F.deriv i w x⟫| ≤ ‖w x‖ * |g i x|) (i : Fin n) (x : X) :
    |T.frameDeriv i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x| := by
  have h := frameDeriv_inner (i := i) (hw.isDiffAt x) (hw.isDiffAt x)
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h, real_inner_comm, ← two_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg i x) two_pos.le

/-- The length of a smooth section is a limit of smooth functions which change at most as fast as
the length. -/
theorem exists_seq_tendsto_norm (hw : F.IsSmooth w) {g : Fin n → X → ℝ}
    (hg : ∀ i x, |⟪w x, F.deriv i w x⟫| ≤ ‖w x‖ * |g i x|) :
    ∃ f : ℕ → X → ℝ, (∀ m, IsSmoothFunction I (f m)) ∧ (∀ m x, |f m x| ≤ ‖w x‖) ∧
      (∀ m i x, |T.frameDeriv i (f m) x| ≤ |g i x|) ∧
      ∀ x, Tendsto (fun m => f m x) atTop (𝓝 ‖w x‖) :=
  MetricFrame.exists_seq_tendsto_norm_of_sq hw.contMDiff_norm_sq (hw.abs_frameDeriv_norm_sq_le hg)

end MetricBundle.IsSmooth

end FurtherProofs.Orbifold
