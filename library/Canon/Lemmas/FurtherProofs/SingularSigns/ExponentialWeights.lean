/-
Exponential weights on the line.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exponential weights on the line

Let `a ≤ b`.  There is a smooth function `φ` with `φ t ≤ a t` and `φ t ≤ b t` whose derivative goes
from `b` to `a`.  The products of a square integrable function, which vanishes for large values of
`τ`, with `exp (w τ)` depend continuously on `w` in the space of square integrable functions.

## Main results

* `FurtherProofs.exists_weight`: the function `φ`.
* `FurtherProofs.deriv_of_affine`: its derivative.
* `FurtherProofs.contDiff_exp_sub`: the function `exp (φ t - x t)`.
* `FurtherProofs.continuous_of_exp_smul`, `FurtherProofs.continuous_exp_smul_of_memLp`: products
  with exponential functions.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

namespace FurtherProofs

/-- A smooth function with `φ t ≤ a t` and `φ t ≤ b t` which is affine for early and for late
times. -/
theorem exists_weight {a b : ℝ} (h : a ≤ b) : ∃ (φ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ φ ∧
    (∀ t ≤ 0, φ t = b * t + c) ∧ (∀ t, 1 ≤ t → φ t = a * t + c) ∧
      ∀ t, φ t ≤ a * t ∧ φ t ≤ b * t := by
  refine ⟨fun t => a * t + (b - a) * ((1 - Real.smoothTransition t) * t - 1), a - b,
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul
      (((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_id).sub contDiff_const)),
    fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · simp only [Real.smoothTransition.zero_of_nonpos ht]
    ring
  · simp only [Real.smoothTransition.one_of_one_le ht]
    ring
  · have h1 : (1 - Real.smoothTransition t) * t ≤ 1 := by
      rcases le_total t 0 with h2 | h2
      · exact (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 (Real.smoothTransition.le_one t)) h2).trans zero_le_one
      rcases le_total 1 t with h3 | h3
      · simp [Real.smoothTransition.one_of_one_le h3]
      · exact mul_le_one₀ (sub_le_self _ (Real.smoothTransition.nonneg t)) h2 h3
    have h2 : -1 ≤ Real.smoothTransition t * t := by
      rcases le_total t 0 with h2 | h2
      · simp [Real.smoothTransition.zero_of_nonpos h2]
      · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (mul_nonneg (Real.smoothTransition.nonneg t) h2)
    constructor <;> nlinarith

/-- The derivative of a function which is affine for early and for late times. -/
theorem deriv_of_affine {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {a b c : ℝ}
    (h₀ : ∀ t ≤ 0, φ t = b * t + c) (h₁ : ∀ t, 1 ≤ t → φ t = a * t + c) :
    (∃ C, ∀ t, |deriv φ t| ≤ C) ∧ Tendsto (deriv φ) atBot (𝓝 b) ∧
      Tendsto (deriv φ) atTop (𝓝 a) := by
  have h2 (t : ℝ) (ht : t < 0) : deriv φ t = b := by
    rw [(eventuallyEq_of_mem (Iio_mem_nhds ht) fun s hs => h₀ s hs.le).deriv_eq]
    simp
  have h3 (t : ℝ) (ht : 1 < t) : deriv φ t = a := by
    rw [(eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs => h₁ s hs.le).deriv_eq]
    simp
  refine ⟨?_, tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun t ht => (h2 t ht).symm),
    tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun t ht => (h3 t ht).symm)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hφ.continuous_deriv (by simp)).continuousOn
  refine ⟨max C (max |a| |b|), fun t => ?_⟩
  rcases lt_or_ge t 0 with h4 | h4
  · simp [h2 t h4]
  rcases lt_or_ge 1 t with h5 | h5
  · simp [h3 t h5]
  · exact (hC t ⟨h4, h5⟩).trans (le_max_left _ _)

/-- If `φ t ≤ x t`, then `exp (φ t - x t)` is a bounded function with bounded derivative. -/
theorem contDiff_exp_sub {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {x C : ℝ} (hC : ∀ t, |deriv φ t| ≤ C)
    (hx : ∀ t, φ t ≤ x * t) : ContDiff ℝ ∞ (fun t => Real.exp (φ t - x * t)) ∧
      (∀ t, deriv (fun t => Real.exp (φ t - x * t)) t = (deriv φ t - x) * Real.exp (φ t - x * t)) ∧
        ∃ K, ∀ t, |Real.exp (φ t - x * t)| ≤ K ∧
          |deriv (fun t => Real.exp (φ t - x * t)) t| ≤ K := by
  have h1 (t : ℝ) : deriv (fun t => Real.exp (φ t - x * t)) t =
      (deriv φ t - x) * Real.exp (φ t - x * t) := by
    have h2 := (hφ.differentiable (by simp) t).hasDerivAt.fun_sub
      (HasDerivAt.const_mul x (hasDerivAt_id t))
    rw [mul_one] at h2
    exact (HasDerivAt.exp h2).deriv.trans (mul_comm _ _)
  have h2 (t : ℝ) : |Real.exp (φ t - x * t)| ≤ 1 := by
    rw [Real.abs_exp, Real.exp_le_one_iff]
    exact sub_nonpos.2 (hx t)
  refine ⟨(hφ.sub (contDiff_const.mul contDiff_id)).exp, h1, max 1 (C + |x|), fun t =>
    ⟨(h2 t).trans (le_max_left _ _), ?_⟩⟩
  rw [h1, abs_mul]
  exact ((mul_le_of_le_one_right (abs_nonneg _) (h2 t)).trans ((abs_sub _ _).trans
    (by gcongr; exact hC t))).trans (le_max_right _ _)

/-- The products of a function `q` which vanishes for large values of `τ` with `exp (w τ)` depend
continuously on `w`. -/
theorem continuous_of_exp_smul {Z : Type*} [TopologicalSpace Z] {w : Z → ℝ} (hw : Continuous w)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ : α → ℝ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {q : α → G} {r : ℝ} (hq : ∀ᵐ x ∂μ, r < |τ x| → q x = 0) {f : Z → Lp G 2 μ}
    (hf : ∀ z, f z =ᵐ[μ] fun x => Real.exp (w z * τ x) • q x) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun z => |w z - w z₀| * r) (𝓝 z₀) (𝓝 0) := by
    have h2 : Continuous fun z => |w z - w z₀| * r := by fun_prop
    simpa using h2.tendsto z₀
  have h2 : Tendsto (fun z => 2 * (|w z - w z₀| * r) * ‖f z₀‖) (𝓝 z₀) (𝓝 0) := by
    simpa using (h1.const_mul 2).mul_const ‖f z₀‖
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [h1.eventually_le_const one_pos] with z hz
  rw [dist_eq_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf z, hf z₀, hq, Lp.coeFn_sub (f z) (f z₀)] with x e1 e2 e3 e4
  rw [e4, Pi.sub_apply, e1, e2]
  rcases lt_or_ge r |τ x| with hx | hx
  · simp [e3 hx]
  have h3 : |(w z - w z₀) * τ x| ≤ |w z - w z₀| * r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h4 : Real.exp (w z * τ x) • q x - Real.exp (w z₀ * τ x) • q x =
      (Real.exp ((w z - w z₀) * τ x) - 1) • Real.exp (w z₀ * τ x) • q x := by
    rw [sub_smul, one_smul, smul_smul, ← Real.exp_add]
    congr 3
    ring
  rw [h4, norm_smul]
  exact mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_le (h3.trans hz)).trans
    (mul_le_mul_of_nonneg_left h3 zero_le_two)) (norm_nonneg _)

/-- If `q` and `exp (a τ) q` are square integrable, then the products of `q` with `exp (ε τ)` depend
continuously on `ε` between zero and `a`. -/
theorem continuous_exp_smul_of_memLp {a : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {τ : α → ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : α → G}
    {f : Icc 0 a → Lp G 2 μ} (hf : ∀ ε, f ε =ᵐ[μ] fun x => Real.exp (ε * τ x) • q x) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun ε₀ => (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have ha : 0 ≤ a := ε₀.2.1.trans ε₀.2.2
  have h1 : MemLp q 2 μ :=
    (Lp.memLp (f ⟨0, left_mem_Icc.2 ha⟩)).ae_eq (by simpa using hf ⟨0, left_mem_Icc.2 ha⟩)
  have h2 : MemLp (fun x => Real.exp (a * τ x) • q x) 2 μ :=
    (Lp.memLp (f ⟨a, right_mem_Icc.2 ha⟩)).ae_eq (hf _)
  have h3 (ε : Icc 0 a) (x : α) :
      ‖Real.exp (ε * τ x) • q x‖ ≤ ‖q x‖ + ‖Real.exp (a * τ x) • q x‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, Real.abs_exp,
      ← one_add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_total (τ x) 0 with h4 | h4
    · exact (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ε.2.1 h4)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ε.2.2 h4)).trans
        (le_add_of_nonneg_left zero_le_one)
  refine (FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
    ((h1.norm.add h2.norm).const_mul 2)
    (F := fun (ε : Icc 0 a) x => Real.exp (ε * τ x) • q x - Real.exp (ε₀ * τ x) • q x)
    (.of_forall fun ε => ((Lp.aestronglyMeasurable (f ε)).congr (hf ε)).sub
      ((Lp.aestronglyMeasurable (f ε₀)).congr (hf ε₀)))
    (.of_forall fun ε => .of_forall fun x => ?_) (.of_forall fun x => ?_)).congr fun ε =>
      eLpNorm_congr_ae ((hf ε).sub (hf ε₀)).symm
  · exact (norm_sub_le _ _).trans ((add_le_add (h3 ε x) (h3 ε₀ x)).trans_eq (two_mul _).symm)
  · have h4 : Continuous fun ε : Icc 0 a => Real.exp (ε * τ x) • q x := by fun_prop
    simpa using (h4.tendsto ε₀).sub_const (Real.exp (ε₀ * τ x) • q x)

/-- The product of a continuous path of vectors with compact support with an exponential function is
square integrable. -/
theorem memLp_exp_smul {f : ℝ → ℝ} (hf : Continuous f) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {q : ℝ → G} (hq : Continuous q) (hc : HasCompactSupport q) :
    MemLp (fun t => Real.exp (f t) • q t) 2 volume :=
  ((Real.continuous_exp.comp hf).smul hq).memLp_of_hasCompactSupport
    (hc.smul_left (f := fun t => Real.exp (f t)))

/-- The same holds for a square integrable function which vanishes for large values of `τ`. -/
theorem memLp_exp_comp_smul {f : ℝ → ℝ} (hf : Continuous f) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {τ : α → ℝ} (hτ : AEStronglyMeasurable τ μ) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {q : α → G} (hq : MemLp q 2 μ) {r : ℝ}
    (h0 : ∀ᵐ x ∂μ, r < |τ x| → q x = 0) : MemLp (fun x => Real.exp (f (τ x)) • q x) 2 μ := by
  have h1 : Continuous fun t => Real.exp (f t) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-r) r) h1.continuousOn
  refine hq.of_le_mul (c := C) ((h1.comp_aestronglyMeasurable hτ).smul hq.1) ?_
  filter_upwards [h0] with x hx
  rcases lt_or_ge r |τ x| with h2 | h2
  · simp [hx h2]
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _ (abs_le.1 h2)) (norm_nonneg _)

end FurtherProofs
