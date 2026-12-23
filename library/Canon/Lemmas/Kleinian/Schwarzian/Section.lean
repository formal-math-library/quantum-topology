/-
The section of Ahlfors and Weill on holomorphic functions of the disc.
-/
import Canon.Lemmas.Kleinian.Schwarzian.AhlforsWeill
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The section of Ahlfors and Weill

For `p` holomorphic in the unit disc with `(1 - |z|²)² |p z| ≤ 2 k < 2`, the functions
`r² p (r z)`, `r < 1`, have the same bound and are analytic on the closed disc.  Their
coefficients tend to `discCoefficient p` off the circle, so in the limit a normalised solution
with this coefficient is univalent in the disc with Schwarzian derivative `p`.

## Main results

* `Kleinian.Schwarzian.exists_solution_discCoefficient`: the section.
-/

open Complex Filter Function MeasureTheory Metric Set StableMappingClass.Moduli Topology
open MeasurableRiemann TopologicalRecursion
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Kleinian.Schwarzian

variable {p : ℂ → ℂ} {k : ℝ}

/-- The coefficient depends continuously on `p` off the circle. -/
theorem tendsto_discCoefficient {a : ℕ → ℂ → ℂ}
    (ha : ∀ w : ℂ, ‖w‖ < 1 → Tendsto (fun n => a n w) atTop (𝓝 (p w))) (z : ℂ) :
    Tendsto (fun n => discCoefficient (a n) z) atTop (𝓝 (discCoefficient p z)) := by
  unfold discCoefficient
  split_ifs with h
  · exact tendsto_const_nhds
  · have hw : ‖conj z⁻¹‖ < 1 := by
      rw [norm_conj, norm_inv]
      exact inv_lt_one_of_one_lt₀ (not_le.1 h)
    exact (((ha _ hw).const_mul _).div_const 2).neg.const_mul _

/-- The Schwarzian derivative passes to locally uniform limits where the derivative is non-zero. -/
theorem tendsto_schwarzianOf {a : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ∀ n, DifferentiableOn ℂ (a n) U) (hlim : TendstoLocallyUniformlyOn a f atTop U)
    {z : ℂ} (hz : z ∈ U) (hne : deriv f z ≠ 0) :
    Tendsto (fun n => schwarzianOf (deriv (a n)) z) atTop (𝓝 (schwarzianOf (deriv f) z)) := by
  have h1 := hlim.deriv (Eventually.of_forall ha) hU
  have d1 : ∀ n, DifferentiableOn ℂ (deriv (a n)) U := fun n => (ha n).deriv hU
  have h2 := h1.deriv (Eventually.of_forall d1) hU
  have h3 := h2.deriv (Eventually.of_forall fun n => (d1 n).deriv hU) hU
  have e1 := h1.tendsto_at hz
  have e2 := h2.tendsto_at hz
  have e3 := h3.tendsto_at hz
  simp only [Function.comp_apply] at e1 e2 e3
  exact (e3.div e1 hne).sub ((((e2.div e1 hne)).pow 2).const_mul (3 / 2))

/-- The function `p` dilated into a larger disc. -/
theorem dilate_spec (hd : DifferentiableOn ℂ p (ball 0 1))
    (hp : ∀ z : ℂ, ‖z‖ < 1 → (1 - ‖z‖ ^ 2) ^ 2 * ‖p z‖ ≤ 2 * k) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    DifferentiableOn ℂ (fun z => (r : ℂ) ^ 2 * p (r * z)) (ball 0 r⁻¹) ∧
      ∀ z : ℂ, ‖z‖ < 1 → (1 - ‖z‖ ^ 2) ^ 2 * ‖(r : ℂ) ^ 2 * p (r * z)‖ ≤ 2 * k := by
  have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
  refine ⟨(hd.comp ((differentiableOn_id).const_mul (r : ℂ)) fun z hz => ?_).const_mul _,
    fun z hz => ?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hn]
    exact (mul_lt_mul_of_pos_left hz h0).trans_eq (mul_inv_cancel₀ h0.ne')
  · have hrz : ‖(r : ℂ) * z‖ = r * ‖z‖ := by rw [norm_mul, hn]
    have hlt : r * ‖z‖ < 1 := by nlinarith [norm_nonneg z]
    have hpz := hp _ (hrz.trans_lt hlt)
    rw [hrz] at hpz
    rw [norm_mul, norm_pow, hn]
    have hsq : (1 - ‖z‖ ^ 2) ^ 2 ≤ (1 - (r * ‖z‖) ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ (by nlinarith [norm_nonneg z]) ?_ 2
      have : r * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) h1.le
      nlinarith [mul_nonneg h0.le (norm_nonneg z)]
    calc (1 - ‖z‖ ^ 2) ^ 2 * (r ^ 2 * ‖p (r * z)‖)
        ≤ (1 - (r * ‖z‖) ^ 2) ^ 2 * (1 * ‖p (r * z)‖) := by
          refine mul_le_mul hsq (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
            (by positivity)
          nlinarith
      _ ≤ 2 * k := by rwa [one_mul]

/-- **The section of Ahlfors and Weill.**  A holomorphic function of the disc with
`(1 - |z|²)² |p z| ≤ 2 k < 2` is the Schwarzian derivative of a normalised weak solution with the
coefficient `discCoefficient p`. -/
theorem exists_solution_discCoefficient (hk0 : 0 ≤ k) (hk : k < 1)
    (hd : DifferentiableOn ℂ p (ball 0 1))
    (hp : ∀ z : ℂ, ‖z‖ < 1 → (1 - ‖z‖ ^ 2) ^ 2 * ‖p z‖ ≤ 2 * k) :
    AEStronglyMeasurable (discCoefficient p) volume ∧
      ∃ (F : ℂ ≃ₜ ℂ) (q : ℂ → ℂ), F 0 = 0 ∧ F 1 = 1 ∧
        HasWeakWirtinger F q (fun z => discCoefficient p z * q z) ∧
        DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, deriv F z ≠ 0 ∧ schwarzianOf (deriv F) z = p z := by
  set r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with hrdef
  have hr : ∀ n, 0 < r n ∧ r n < 1 := fun n => by
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
    have h3 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hrdef]
    constructor <;> linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2))⁻¹ atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      simpa [one_div, Pi.inv_def] using hinv
    simpa [hrdef] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  set a : ℕ → ℂ → ℂ := fun n z => (r n : ℂ) ^ 2 * p (r n * z)
  have hspec := fun n => dilate_spec hd hp (hr n).1 (hr n).2
  choose e he hbel hhol hS using fun n => exists_normalised_schwarzian hk0 hk
    (one_lt_inv_iff₀.2 ⟨(hr n).1, (hr n).2⟩) (hspec n).1 (hspec n).2
  have hapt : ∀ w : ℂ, ‖w‖ < 1 → Tendsto (fun n => a n w) atTop (𝓝 (p w)) := fun w hw => by
    have hc : Tendsto (fun n => (r n : ℂ)) atTop (𝓝 1) :=
      (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).comp hrt
    have hpw : ContinuousAt p w :=
      (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).continuousAt
    simpa [a] using (hc.pow 2).mul (hpw.tendsto.comp (by simpa using hc.mul_const w))
  have hνc : ∀ n, Continuous (discCoefficient (a n)) := fun n => by
    have heq : discCoefficient (a n) = fun z => wirtingerBar (e n) z / wirtinger (e n) z := by
      funext z
      rw [hbel n z, mul_div_cancel_right₀ _ ((he n).wirtinger_ne_zero z)]
    rw [heq]
    exact (he n).continuous_wirtinger.2.div (he n).continuous_wirtinger.1 (he n).wirtinger_ne_zero
  have hlim := tendsto_discCoefficient hapt
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hνc n).aestronglyMeasurable)
    (ae_of_all _ hlim), ?_⟩
  obtain ⟨F, q, σ, hσ, hF0, hF1, hu, hw⟩ := exists_hasWeakWirtinger_limit hk0 hk he
    (fun n => (hνc n).aestronglyMeasurable)
    (fun n => ae_of_all _ (norm_discCoefficient_le hk0 (hspec n).2))
    (fun n => ae_of_all _ (hbel n)) (ae_of_all _ hlim)
  have hlu : TendstoLocallyUniformlyOn (fun n => ⇑(e (σ n))) F atTop (ball 0 1) :=
    ((hu 1).1.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    hlu.differentiableOn (Eventually.of_forall fun n => hhol (σ n)) isOpen_ball
  refine ⟨F, q, hF0, hF1, hw, hFd, fun z hz => ?_⟩
  have hne := deriv_ne_zero_of_injOn isOpen_ball hFd F.injective.injOn hz
  refine ⟨hne, tendsto_nhds_unique
    (tendsto_schwarzianOf isOpen_ball (fun n => hhol (σ n)) hlu hz hne) ?_⟩
  simp only [fun n => (hS (σ n) z hz).2]
  exact (hapt z (mem_ball_zero_iff.1 hz)).comp hσ.tendsto_atTop

end Kleinian.Schwarzian
