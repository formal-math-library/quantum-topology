/-
Holomorphic functions off a hypersurface that are combinations of derivatives of a plurisubharmonic
function.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HypersurfacePoles

/-!
# Functions without poles and plurisubharmonic functions

A holomorphic function off a hypersurface that is a combination, with continuous coefficients, of
the first derivatives of a continuous plurisubharmonic function has no poles: the mean over a ball
of the square of the derivative of such a function is at most a multiple of the square of its
oscillation over the square of the radius.

## Main results

* `FurtherTheory.Faithful.exists_integral_sq_fderiv_le`: the derivative in the mean.
* `FurtherTheory.Faithful.exists_isHomogeneous_of_levi`: a homogeneous function of this kind is a
  polynomial.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ}

/-- The product of a continuous function with support in the unit ball and a function that is
continuous on the unit ball is integrable. -/
theorem integrable_mul_of_tsupport {φ h : (Fin m → ℂ) → ℝ} (hφ : Continuous φ)
    (hs : tsupport φ ⊆ closedBall 0 1) (hh : ContinuousOn h (closedBall 0 1)) :
    Integrable fun w => φ w * h w := by
  refine (integrableOn_iff_integrable_of_support_subset fun w hw =>
    hs (subset_tsupport _ fun h0 => hw ?_)).1
    ((hφ.continuousOn.mul hh).integrableOn_compact (isCompact_closedBall 0 1))
  simp [h0]

/-- Integration by parts against a smooth function with support in the unit ball. -/
theorem integral_mul_fderiv_of_tsupport {φ W : (Fin m → ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hs : tsupport φ ⊆ closedBall 0 1)
    (hW : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ContDiffAt ℝ 1 W w) (v : Fin m → ℂ) :
    ∫ w, φ w * fderiv ℝ W w v = -∫ w, fderiv ℝ φ w v * W w := by
  have hc := fun w hw => (hW w hw).continuousAt.continuousWithinAt (s := closedBall 0 1)
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_tsupport ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs) hc)
    (integrable_mul_of_tsupport hφ.continuous hs fun w hw =>
      (((hW w hw).fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt)
    (integrable_mul_of_tsupport hφ.continuous hs hc)
    (fun w _ => hφ.differentiable one_ne_zero w)
    fun w hw => (hW w (hs hw)).differentiableAt one_ne_zero

/-- Two integrations by parts. -/
theorem integral_mul_fderiv_fderiv_of_tsupport {φ W : (Fin m → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hs : tsupport φ ⊆ closedBall 0 1)
    (hW : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ContDiffAt ℝ 2 W w) (v : Fin m → ℂ) :
    ∫ w, φ w * fderiv ℝ (fun w => fderiv ℝ W w v) w v =
      ∫ w, fderiv ℝ (fun w => fderiv ℝ φ w v) w v * W w := by
  rw [integral_mul_fderiv_of_tsupport (hφ.of_le one_le_two) hs (fun w hw =>
      ((hW w hw).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const) v,
    integral_mul_fderiv_of_tsupport (φ := fun w => fderiv ℝ φ w v)
      ((hφ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs) (fun w hw => (hW w hw).of_le one_le_two) v,
    neg_neg]

/-- The second derivative of a square. -/
theorem fderiv_fderiv_sq {U : (Fin m → ℂ) → ℝ} {w : Fin m → ℂ} (hU : ContDiffAt ℝ 2 U w)
    (v : Fin m → ℂ) : fderiv ℝ (fun w => fderiv ℝ (fun w => U w ^ 2) w v) w v =
      2 * (fderiv ℝ U w v ^ 2 + U w * fderiv ℝ (fderiv ℝ U) w v v) := by
  have h1 : (fun w => fderiv ℝ (fun w => U w ^ 2) w v) =ᶠ[𝓝 w]
      fun w => 2 * (U w * fderiv ℝ U w v) := by
    filter_upwards [hU.eventually (by simp)] with y hy
    have h2 := ((hy.differentiableAt (by simp)).hasFDerivAt.pow 2).fderiv
    rw [h2]
    simp
    ring
  rw [h1.fderiv_eq]
  have h3 : HasFDerivAt (fun w => fderiv ℝ U w v) ((fderiv ℝ (fderiv ℝ U) w).flip v) w := by
    have h4 := ((hU.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    simpa using h4.clm_apply (hasFDerivAt_const v w)
  have h5 : HasFDerivAt (fun w => 2 * (U w * fderiv ℝ U w v)) _ w :=
    ((hU.differentiableAt (by simp)).hasFDerivAt.mul h3).const_mul 2
  rw [h5.fderiv]
  simp
  ring

/-- **The derivative of a plurisubharmonic function** on the unit ball is bounded in the mean by its
supremum. -/
theorem exists_integral_sq_fderiv_le (v : Fin m → ℂ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (U : (Fin m → ℂ) → ℝ) (A : ℝ), (∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ContDiffAt ℝ 2 U w ∧
      0 ≤ fderiv ℝ (fderiv ℝ U) w v v + fderiv ℝ (fderiv ℝ U) w (Complex.I • v) (Complex.I • v) ∧
      0 ≤ U w ∧ U w ≤ A) → ∫ w, circularBump w * fderiv ℝ U w v ^ 2 ≤ B * A ^ 2 := by
  have hs : tsupport (circularBump (m := m)) ⊆ closedBall 0 1 :=
    tsupport_circularBump_subset.trans ball_subset_closedBall
  have hφ : ContDiff ℝ 2 (circularBump (m := m)) := contDiff_infty.1 contDiff_circularBump 2
  let D : (Fin m → ℂ) → (Fin m → ℂ) → ℝ := fun a w =>
    fderiv ℝ (fun w => fderiv ℝ circularBump w a) w a
  have hD : ∀ a, Continuous (D a) := fun a =>
    (((hφ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hDs : ∀ a, tsupport (D a) ⊆ closedBall 0 1 := fun a =>
    ((tsupport_fderiv_apply_subset ℝ a).trans (tsupport_fderiv_apply_subset ℝ a)).trans hs
  have hDi : ∀ a, Integrable fun w => |D a w| := fun a =>
    ((hD a).integrable_of_hasCompactSupport
      ((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) (hDs a))).abs
  refine ⟨((∫ w, |D v w|) + ∫ w, |D (Complex.I • v) w|) / 2, by positivity, fun U A hU => ?_⟩
  have hW : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ContDiffAt ℝ 2 (fun w => U w ^ 2) w :=
    fun w hw => (hU w hw).1.pow 2
  have hWc : ContinuousOn (fun w => U w ^ 2) (closedBall 0 1) := fun w hw =>
    (hW w hw).continuousAt.continuousWithinAt
  -- the second derivatives of the square
  let E : (Fin m → ℂ) → (Fin m → ℂ) → ℝ := fun a w =>
    fderiv ℝ (fun w => fderiv ℝ (fun w => U w ^ 2) w a) w a
  have hE : ∀ a, ContinuousOn (E a) (closedBall 0 1) := fun a w hw =>
    (((((hW w hw).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).fderiv_right (m := 0)
      le_rfl).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have h1 : ∀ a, ∫ w, circularBump w * E a w ≤ A ^ 2 * ∫ w, |D a w| := fun a => by
    rw [integral_mul_fderiv_fderiv_of_tsupport hφ hs hW a, ← integral_const_mul]
    refine integral_mono (integrable_mul_of_tsupport (hD a) (hDs a) hWc) ((hDi a).const_mul _)
      fun w => ?_
    by_cases hw : w ∈ closedBall (0 : Fin m → ℂ) 1
    · obtain ⟨-, -, h2, h3⟩ := hU w hw
      have h4 : U w ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ h2 h3 2
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans_eq (mul_comm _ _))
    · have h2 : D a w = 0 := by
        by_contra h2
        exact hw (hDs a (subset_tsupport _ h2))
      show D a w * _ ≤ _ * |D a w|
      simp [h2]
  have hdc : ContinuousOn (fun w => fderiv ℝ U w v ^ 2) (closedBall 0 1) := fun w hw =>
    ((((hU w hw).1.fderiv_right (m := 1) le_rfl).continuousAt.clm_apply
      continuousAt_const).pow 2).continuousWithinAt
  have h2 : ∫ w, circularBump w * fderiv ℝ U w v ^ 2 ≤
      ∫ w, (circularBump w * E v w + circularBump w * E (Complex.I • v) w) / 2 := by
    refine integral_mono (integrable_mul_of_tsupport hφ.continuous hs hdc)
      (((integrable_mul_of_tsupport hφ.continuous hs (hE v)).add
        (integrable_mul_of_tsupport hφ.continuous hs (hE _))).div_const 2) fun w => ?_
    by_cases hw : w ∈ closedBall (0 : Fin m → ℂ) 1
    · obtain ⟨h2, h3, h4, -⟩ := hU w hw
      have h5 : 0 ≤ circularBump w := Real.smoothTransition.nonneg _
      have h6 := mul_nonneg h5 (add_nonneg (sq_nonneg (fderiv ℝ U w (Complex.I • v)))
        (mul_nonneg h4 h3))
      simp only [E, fderiv_fderiv_sq h2]
      linarith
    · have h2 : circularBump w = 0 := by
        by_contra h2
        exact hw (hs (subset_tsupport _ h2))
      simp [h2]
  rw [integral_div, integral_add (integrable_mul_of_tsupport hφ.continuous hs (hE v))
    (integrable_mul_of_tsupport hφ.continuous hs (hE _))] at h2
  linarith [h1 v, h1 (Complex.I • v)]

section Ball

variable {ι : Type*} [Fintype ι] {v : ι → Fin m → ℂ} {p : ι → (Fin m → ℂ) → ℂ}
  {u : (Fin m → ℂ) → ℝ} {f g : (Fin m → ℂ) → ℂ}

/-- A holomorphic function that is a combination of derivatives of a continuous plurisubharmonic
function grows more slowly than the inverse of the distance to the boundary. -/
theorem exists_mul_norm_le_of_levi {z₀ : Fin m → ℂ} {O : Set (Fin m → ℂ)}
    (hf : ∀ y ∈ O, DifferentiableAt ℂ f y) (hu : ∀ y ∈ O, ContDiffAt ℝ 2 u y)
    (hL : ∀ y ∈ O, ∀ w, 0 ≤ fderiv ℝ (fderiv ℝ u) y w w +
      fderiv ℝ (fderiv ℝ u) y (Complex.I • w) (Complex.I • w))
    (h : ∀ y ∈ O, f y = g y + ∑ j, p j y * (fderiv ℝ u y (v j) : ℝ)) (hu₀ : ContinuousAt u z₀)
    (hg₀ : ContinuousAt g z₀) (hp₀ : ∀ j, ContinuousAt (p j) z₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z r, ‖z - z₀‖ < δ → 0 < r → r < δ → closedBall z r ⊆ O → r * ‖f z‖ ≤ ε := by
  have hs : tsupport (circularBump (m := m)) ⊆ closedBall 0 1 :=
    tsupport_circularBump_subset.trans ball_subset_closedBall
  choose B hB0 hB using fun j => exists_integral_sq_fderiv_le (v j)
  set c := ∫ w : Fin m → ℂ, circularBump w with hc
  have hc0 : 0 < c := integral_circularBump_pos
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set M := ‖g z₀‖ + 1 with hM
  set P := (∑ j, ‖p j z₀‖) + 1 with hP
  have hP0 : 0 < P := by positivity
  have hBs : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB0 j
  set η := c * ε / (2 * (P * (N * c + 4 * ∑ j, B j) + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hpP : ∀ j, ‖p j z₀‖ < P := fun j =>
    (Finset.single_le_sum (fun j _ => norm_nonneg (p j z₀)) (Finset.mem_univ j)).trans_lt
      (lt_add_one _)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hg₀.norm.eventually (gt_mem_nhds (lt_add_one ‖g z₀‖))).and
      (eventually_all.2 fun j => (hp₀ j).norm.eventually (gt_mem_nhds (hpP j)))).and
        (hu₀.eventually (Metric.ball_mem_nhds _ hη0)))
  refine ⟨min (ρ / 2) (ε / (2 * M)), by positivity, fun z r hz hr hrδ hO => ?_⟩
  rw [lt_min_iff] at hz hrδ
  have hb : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, z + r • w ∈ O ∧ z + r • w ∈ ball z₀ ρ :=
    fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      have h1 : ‖r • w‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hw
      refine ⟨hO (by rwa [mem_closedBall_iff_norm, add_sub_cancel_left]), ?_⟩
      rw [mem_ball_iff_norm, add_sub_right_comm]
      linarith [norm_add_le (z - z₀) (r • w), hz.1, hrδ.1]
  let U : (Fin m → ℂ) → ℝ := fun w => u (z + r • w) - u z₀ + η
  have hU1 : fderiv ℝ U = fun w => r • fderiv ℝ u (z + r • w) := funext fun w => by
    simp only [U]
    rw [fderiv_add_const, fderiv_sub_const, fderiv_comp_smul (f := fun y => u (z + y)),
      fderiv_comp_add_left]
  have hU2 : ∀ w a, fderiv ℝ (fderiv ℝ U) w a a = r ^ 2 * fderiv ℝ (fderiv ℝ u) (z + r • w) a a :=
    fun w a => by
      rw [hU1]
      have h1 := congrFun (fderiv_const_smul_field (𝕜 := ℝ)
        (f := fun w => fderiv ℝ u (z + r • w)) r) w
      rw [Pi.smul_apply, fderiv_comp_smul (f := fun y => fderiv ℝ u (z + y)), fderiv_comp_add_left,
        smul_smul, ← sq] at h1
      exact congrArg (fun L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ => L a a) h1
  have hUs : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ContDiffAt ℝ 2 U w := fun w hw =>
    (((hu _ (hb w hw).1).comp w (contDiff_const.add (contDiff_const_smul r)).contDiffAt).sub
      contDiffAt_const).add contDiffAt_const
  have hUA : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, 0 ≤ U w ∧ U w ≤ 2 * η := fun w hw => by
    have h1 := abs_lt.1 (hball _ (hb w hw).2).2
    constructor <;> simp only [U] <;> linarith [h1.1, h1.2]
  have hI : ∀ j, ∫ w, circularBump w * fderiv ℝ U w (v j) ^ 2 ≤ B j * (2 * η) ^ 2 := fun j =>
    hB j U _ fun w hw => ⟨hUs w hw, by
      rw [hU2, hU2, ← mul_add]
      exact mul_nonneg (sq_nonneg r) (hL _ (hb w hw).1 _), hUA w hw⟩
  have hIi : ∀ j, Integrable fun w => circularBump w * fderiv ℝ U w (v j) ^ 2 := fun j =>
    integrable_mul_of_tsupport contDiff_circularBump.continuous hs fun w hw =>
      ((((hUs w hw).fderiv_right (m := 1) le_rfl).continuousAt.clm_apply
        continuousAt_const).pow 2).continuousWithinAt
  have hφi : Integrable (circularBump (m := m)) :=
    contDiff_circularBump.continuous.integrable_of_hasCompactSupport hasCompactSupport_circularBump
  -- the mean of the function over the ball
  have h1 := integral_circularBump_mul (h := fun w => f (z + r • w)) fun w hw =>
    (hf _ (hb w hw).1).comp w (by fun_prop)
  rw [smul_zero, add_zero] at h1
  have h2 : ‖(r : ℂ) * ∫ w : Fin m → ℂ, (circularBump w : ℂ) * f (z + r • w)‖ ≤
      ∫ w, (circularBump w * (r * M + P * (N * η)) +
        P / η * ∑ j, circularBump w * fderiv ℝ U w (v j) ^ 2) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hφi.mul_const _).add
      ((integrable_finsetSum _ fun j _ => hIi j).const_mul _)) (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ closedBall (0 : Fin m → ℂ) 1
    · have h0 : 0 ≤ circularBump w := Real.smoothTransition.nonneg _
      have h3 : ‖f (z + r • w)‖ ≤ M + ∑ j, P * |fderiv ℝ u (z + r • w) (v j)| := by
        rw [h _ (hb w hw).1]
        refine (norm_add_le _ _).trans (add_le_add (hball _ (hb w hw).2).1.1.le
          (norm_sum_le_of_le _ fun j _ => ?_))
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right ((hball _ (hb w hw).2).1.2 j).le (norm_nonneg _)
      have h4 : ∀ j, r * (P * |fderiv ℝ u (z + r • w) (v j)|) ≤
          P * η + P / η * fderiv ℝ U w (v j) ^ 2 := fun j => by
        have h5 : fderiv ℝ U w (v j) = r * fderiv ℝ u (z + r • w) (v j) := by
          rw [hU1]
          rfl
        have h6 : r * |fderiv ℝ u (z + r • w) (v j)| = |fderiv ℝ U w (v j)| := by
          rw [h5, abs_mul, abs_of_pos hr]
        have h7 : |fderiv ℝ U w (v j)| ≤ η + fderiv ℝ U w (v j) ^ 2 / η := by
          rw [← sub_le_iff_le_add', le_div_iff₀ hη0, ← sq_abs]
          nlinarith [sq_nonneg (|fderiv ℝ U w (v j)| - η), abs_nonneg (fderiv ℝ U w (v j))]
        rw [mul_left_comm, h6, div_mul_eq_mul_div, mul_div_assoc, ← mul_add]
        exact mul_le_mul_of_nonneg_left h7 hP0.le
      have h5 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h4 j
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← Finset.mul_sum, ← Finset.mul_sum (a := P / η)] at h5
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg h0, mul_left_comm, ← Finset.mul_sum, mul_left_comm (P / η), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ h0
      linarith [mul_le_mul_of_nonneg_left h3 hr.le]
    · have h2 : circularBump w = 0 := by
        by_contra h2
        exact hw (hs (subset_tsupport _ h2))
      simp [h2]
  rw [integral_add (hφi.mul_const _) ((integrable_finsetSum _ fun j _ => hIi j).const_mul _),
    integral_const_mul, integral_mul_const, integral_finsetSum _ fun j _ => hIi j, h1, norm_mul,
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hc0.le] at h2
  have h3 : P / η * ∑ j, ∫ w, circularBump w * fderiv ℝ U w (v j) ^ 2 ≤
      P * (4 * ∑ j, B j) * η := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hI j)
      (by positivity)).trans_eq ?_
    rw [← Finset.sum_mul]
    field_simp
    ring
  have h4 : η * (2 * (P * (N * c + 4 * ∑ j, B j) + 1)) = c * ε := div_mul_cancel₀ _ (by positivity)
  have h5 := (lt_div_iff₀ (by positivity)).1 hrδ.2
  refine le_of_mul_le_mul_left ?_ hc0
  nlinarith

/-- **Holomorphic functions without poles.**  A homogeneous function that is holomorphic off a
hypersurface and a combination, with continuous coefficients, of derivatives of a continuous
plurisubharmonic function is a polynomial. -/
theorem exists_isHomogeneous_of_levi {k l : ℕ} {R : MvPolynomial (Fin m) ℂ} (hR : R ≠ 0)
    (hRl : R.IsHomogeneous l) (hu : ContinuousOn u {0}ᶜ)
    (hu' : ∀ z, MvPolynomial.eval z R ≠ 0 → ContDiffAt ℝ ∞ u z)
    (hL : ∀ z, MvPolynomial.eval z R ≠ 0 → ∀ w, 0 ≤ fderiv ℝ (fderiv ℝ u) z w w +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • w) (Complex.I • w))
    (hg : ContinuousOn g {0}ᶜ) (hp : ∀ j, ContinuousOn (p j) {0}ᶜ)
    (hf : ∀ z, MvPolynomial.eval z R ≠ 0 → DifferentiableAt ℂ f z)
    (hfg : ∀ z, MvPolynomial.eval z R ≠ 0 → f z = g z + ∑ j, p j z * (fderiv ℝ u z (v j) : ℝ))
    (hfk : ∀ a : ℂ, a ≠ 0 → ∀ z, f (a • z) = a ^ k * f z) :
    ∃ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k ∧
      ∀ z, MvPolynomial.eval z R ≠ 0 → f z = MvPolynomial.eval z P := by
  obtain ⟨Q, e, hQe, hQ, hQR⟩ := exists_squarefree_isHomogeneous hR hRl
  have hd : ∀ P : MvPolynomial (Fin m) ℂ, ContDiff ℂ ∞ fun z => MvPolynomial.eval z P := fun P =>
    contDiff_iff_contDiffAt.2 fun z => (AnalyticOnNhd.eval_mvPolynomial P z trivial).contDiffAt
  have h0 : ∀ z : Fin m → ℂ, z ≠ 0 → {0}ᶜ ∈ 𝓝 z := fun z hz => isOpen_compl_singleton.mem_nhds hz
  let G : (Fin m → ℂ) → ℂ := fun z => MvPolynomial.eval z Q * f z
  have hG' : ∀ z, MvPolynomial.eval z R ≠ 0 → DifferentiableAt ℂ G z := fun z hz =>
    ((hd Q).differentiable (by simp) z).mul (hf z hz)
  have hG : ∀ z ≠ 0, ContinuousAt G z := fun z hz => by
    by_cases hzR : MvPolynomial.eval z R = 0
    · exact continuousAt_mul_of_mul_norm_le (S := {z | MvPolynomial.eval z R = 0})
        (isClosed_eq (hd R).continuous continuous_const) hzR
        (fun ε hε => exists_mul_norm_le_of_levi (O := {z | MvPolynomial.eval z R = 0}ᶜ) hf
          (fun y hy => contDiffAt_infty.1 (hu' y hy) 2) hL hfg (hu.continuousAt (h0 z hz))
          (hg.continuousAt (h0 z hz)) (fun j => (hp j).continuousAt (h0 z hz)) hε)
        ((hd Q).restrict_scalars ℝ) fun y hy => (hQR y).2 hy
    · exact (hG' z hzR).continuousAt
  -- the product with the equation of the hypersurface is a polynomial
  obtain ⟨P, hP, hPG⟩ := exists_isHomogeneous_of_fderiv (ι := Empty) (k := e + k) (u := 0) (f := G)
    (g := G) (v := nofun) (p := nofun) hR hRl continuousOn_const (fun z _ => contDiffAt_const)
    (fun z hz => (hG z hz).continuousWithinAt) hG' (fun z _ => by simp) fun a ha z => by
      simp only [G, hfk a ha, eval_smul_of_isHomogeneous hQe, pow_add]
      ring
  obtain ⟨T, rfl⟩ := dvd_of_squarefree hQ (P := P) fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · have he : e ≠ 0 := by
        rintro rfl
        refine hQ.ne_zero (MvPolynomial.funext fun z => ?_)
        have h := eval_smul_of_isHomogeneous hQe 0 z
        rw [zero_smul, hz, pow_zero, one_mul] at h
        rw [← h, map_zero]
      have h1 := eval_smul_of_isHomogeneous hP 0 0
      rwa [zero_smul, zero_pow (by omega), zero_mul] at h1
    · set S : Set (Fin m → ℂ) := {z | MvPolynomial.eval z R ≠ 0}
      have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_eval_ne_zero hR z)
      have h1 : G =ᶠ[𝓝[S] z] fun z => MvPolynomial.eval z P := eventually_mem_nhdsWithin.mono hPG
      exact (tendsto_nhds_unique_of_eventuallyEq ((hG z hz0).mono_left nhdsWithin_le_nhds)
        ((hd P).continuous.continuousAt.mono_left nhdsWithin_le_nhds) h1).symm.trans
          (mul_eq_zero_of_left hz _)
  -- so the function is one
  exact exists_isHomogeneous_of_fderiv (ι := Empty) (u := 0) (v := nofun) (p := nofun)
    (g := fun z => MvPolynomial.eval z T) hR hRl continuousOn_const (fun z _ => contDiffAt_const)
    (hd T).continuous.continuousOn hf (fun z hz => by
      have h1 := hPG z hz
      rw [map_mul] at h1
      simpa using mul_left_cancel₀ (mt (hQR z).1 hz) h1) hfk

end Ball

end FurtherTheory.Faithful
