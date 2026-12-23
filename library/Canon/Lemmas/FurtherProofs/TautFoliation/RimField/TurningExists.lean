/-
Functions by which the space model can turn.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Turning
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Functions with zeros close together on the unit circle

For every `n` and every unit number `b` there is a function by which the space model can turn, with
`2 n` zeros on the unit circle: where `w ^ n = b` it grows, and where `w ^ n = -b` it falls.

## Main results

* `RimField.isTurning_turningFunction`: the function `RimField.turningFunction n b`;
* `RimField.rimZeros_turningFunction`: its zeros;
* `RimField.arc_turningFunction_subset`: the arcs between them are short.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- A smooth function which is `arcsin` near zero, and vanishes only there. -/
def softArcsin (y : ℝ) : ℝ :=
  Real.smoothTransition (3 - 8 * y ^ 2) * Real.arcsin y +
    (1 - Real.smoothTransition (3 - 8 * y ^ 2)) * y

theorem softArcsin_eq {y : ℝ} (hy : |y| ≤ 1 / 2) : softArcsin y = Real.arcsin y := by
  have h1 : y ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  rw [softArcsin, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_softArcsin : ContDiff ℝ ∞ softArcsin := by
  have hs : ContDiff ℝ ∞ fun y : ℝ => Real.smoothTransition (3 - 8 * y ^ 2) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : |y| < 1
  · have h := abs_lt.1 hy
    exact (hs.contDiffAt.mul (Real.contDiffAt_arcsin h.1.ne' h.2.ne)).add
      ((contDiffAt_const.sub hs.contDiffAt).mul contDiffAt_id)
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ z in 𝓝 y, 3 - 8 * z ^ 2 < 0 := by
      have h2 : 1 ≤ y ^ 2 := by
        rw [← sq_abs]
        exact one_le_pow₀ (not_lt.1 hy)
      have h3 : Continuous fun z : ℝ => 3 - 8 * z ^ 2 := by fun_prop
      exact h3.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1] with z hz
    rw [softArcsin, Real.smoothTransition.zero_of_nonpos hz.le]
    simp

theorem softArcsin_eq_zero_iff {y : ℝ} : softArcsin y = 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, softArcsin]⟩
  have h0 := Real.smoothTransition.nonneg (3 - 8 * y ^ 2)
  have h1 := Real.smoothTransition.le_one (3 - 8 * y ^ 2)
  rw [softArcsin] at h
  set s := Real.smoothTransition (3 - 8 * y ^ 2)
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have h2 : Real.arcsin y < 0 := Real.arcsin_lt_zero.2 hy
    nlinarith [mul_nonneg h0 (neg_nonneg.2 h2.le),
      mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hy.le)]
  · exact hy
  · have h2 : 0 < Real.arcsin y := Real.arcsin_pos.2 hy
    nlinarith [mul_nonneg h0 h2.le, mul_nonneg (sub_nonneg.2 h1) hy.le]

/-- The `n`-th power of the direction of a point, compared with a unit number. -/
def power (n : ℕ) (b z : ℂ) : ℂ := (z / ‖z‖) ^ n / b

variable {n : ℕ} {b : ℂ}

theorem power_mul (z : ℂ) {r : ℝ} (hr : 0 < r) : power n b (r * z) = power n b z := by
  rw [power, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hr.ne')]
  rfl

theorem power_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : power n b w = w ^ n / b := by
  simp [power, hw]

theorem norm_power (hb : ‖b‖ = 1) {z : ℂ} (hz : z ≠ 0) : ‖power n b z‖ = 1 := by
  simp [power, hb, hz]

theorem contDiffAt_power {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (power n b) z := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  exact ((contDiffAt_id.mul (h.inv h0)).pow n).div_const b

/-- The function by which the model turns. -/
def turningFunction (n : ℕ) (b z : ℂ) : ℝ :=
  Real.smoothTransition (8 * normSq z - 1) * (softArcsin (power n b z).im / n)

theorem turningFunction_eq {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    turningFunction n b z = softArcsin (power n b z).im / n := by
  rw [turningFunction, Real.smoothTransition.one_of_one_le, one_mul]
  rw [normSq_eq_norm_sq]
  nlinarith

theorem contDiff_turningFunction : ContDiff ℝ ∞ (turningFunction n b) := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
    have h : (fun z : ℂ => normSq z) = fun z => ‖z‖ ^ 2 := funext normSq_eq_norm_sq
    exact h ▸ contDiff_id.norm_sq ℝ
  have hs : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (8 * normSq z - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hn).sub contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hn.continuous.continuousAt.eventually (gt_mem_nhds
      (show normSq (0 : ℂ) < 1 / 8 by norm_num))] with z hz
    rw [turningFunction, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · exact hs.contDiffAt.mul ((contDiff_softArcsin.contDiffAt.comp z
      (Complex.imCLM.contDiff.contDiffAt.comp z (contDiffAt_power hz))).div_const _)

theorem turningFunction_eq_zero_iff (hn : n ≠ 0) (hb : ‖b‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) :
    turningFunction n b w = 0 ↔ w ^ n = b ∨ w ^ n = -b := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  rw [turningFunction_eq (by rw [hw]; norm_num), div_eq_zero_iff, softArcsin_eq_zero_iff,
    or_iff_left (by exact_mod_cast hn), power_of_norm_eq_one hw]
  have h1 : ‖w ^ n / b‖ = 1 := by simp [hw, hb]
  refine ⟨fun h => ?_, ?_⟩
  · have h2 : ((w ^ n / b).re : ℂ) = w ^ n / b := Complex.ext rfl (by simp [h])
    have h3 : |(w ^ n / b).re| = 1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, h2, h1]
    rcases eq_or_eq_neg_of_abs_eq h3 with h4 | h4 <;> rw [h4] at h2
    · exact .inl (by field_simp at h2; simpa using h2.symm)
    · exact .inr (by field_simp at h2; simpa using h2.symm)
  · rintro (h | h) <;> rw [h]
    · rw [div_self hb0, one_im]
    · rw [neg_div, div_self hb0, neg_im, one_im, neg_zero]

/-- Near a point of the unit circle whose power is `σ b` the function is `σ` times the angle. -/
theorem eventually_turningFunction (hn : n ≠ 0) (hb : b ≠ 0) {w : ℂ} (hw : ‖w‖ = 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : w ^ n = σ * b) :
    ∀ᶠ θ : ℝ in 𝓝 0, turningFunction n b (w * exp (θ * I)) = σ * θ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.bot_lt
  have h1 : ∀ᶠ θ : ℝ in 𝓝 0, |n * θ| < 1 / 2 :=
    (continuous_const.mul continuous_id).abs.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h1] with θ hθ
  have h2 : ‖w * exp (θ * I)‖ = 1 := by rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h3 : power n b (w * exp (θ * I)) = σ * exp ((n * θ : ℝ) * I) := by
    rw [power_of_norm_eq_one h2, mul_pow, h, ← Complex.exp_nat_mul]
    push_cast
    field_simp
  have h4 : (power n b (w * exp (θ * I))).im = Real.sin (σ * (n * θ)) := by
    rw [h3, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rcases hσ with rfl | rfl <;> simp
  have h5 : |σ * (n * θ)| < 1 / 2 := by
    rcases hσ with rfl | rfl <;> simpa using hθ
  have h6 := abs_lt.1 h5
  have h7 := Real.one_le_pi_div_two
  rw [turningFunction_eq (by rw [h2]; norm_num), h4,
    softArcsin_eq (Real.abs_sin_le_abs.trans h5.le), Real.arcsin_sin (by linarith) (by linarith)]
  field_simp

/-- A number has finitely many roots. -/
theorem finite_setOf_pow_eq (hn : n ≠ 0) (a : ℂ) : {w : ℂ | w ^ n = a}.Finite :=
  ((Polynomial.nthRoots n a).toFinset.finite_toSet).subset fun w hw => by
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hw

/-- The space model can turn by this function. -/
theorem isTurning_turningFunction (hn : n ≠ 0) (hb : ‖b‖ = 1) :
    IsTurning (turningFunction n b) := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  have hfin := finite_setOf_pow_eq hn
  refine ⟨contDiff_turningFunction, ?_, fun z r hz hr => ?_, ?_, ?_, fun w hw h => ?_⟩
  · have hc : Continuous fun z : ℂ => normSq z := Complex.continuous_normSq
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show normSq (0 : ℂ) < 1 / 8 by norm_num))] with z hz
    rw [turningFunction, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h1 : 1 / 2 ≤ ‖(r : ℂ) * z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith
    rw [turningFunction_eq h1, turningFunction_eq hz, power_mul z (by linarith)]
  · exact ((hfin b).union (hfin (-b))).subset fun w hw =>
      (turningFunction_eq_zero_iff hn hb hw.1).1 hw.2
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero hn)
    have h1 : ‖w‖ = 1 := by
      have h2 : ‖w‖ ^ n = 1 := by rw [← norm_pow, hw, hb]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h2
    exact ⟨w, h1, (turningFunction_eq_zero_iff hn hb h1).2 (.inl hw)⟩
  · rcases (turningFunction_eq_zero_iff hn hb hw).1 h with h1 | h1
    · exact ⟨1, .inl rfl, eventually_turningFunction hn hb0 hw (.inl rfl) (by simp [h1])⟩
    · exact ⟨-1, .inr rfl, eventually_turningFunction hn hb0 hw (.inr rfl) (by simp [h1])⟩

theorem rimZeros_turningFunction (hn : n ≠ 0) (hb : ‖b‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    rimZeros (turningFunction n b) σ = {w | w ^ n = σ * b} := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  ext w
  constructor
  · rintro ⟨hw, h⟩
    by_contra h1
    have h2 : w ^ n = (-σ : ℝ) * b := by
      have h3 := (turningFunction_eq_zero_iff hn hb hw).1
        (by simpa using h.self_of_nhds)
      rcases hσ with rfl | rfl <;> simp_all
    have h3 := eventually_turningFunction hn hb0 hw (σ := -σ)
      (by rcases hσ with rfl | rfl <;> simp) h2
    obtain ⟨θ, ⟨h4, h5⟩, hθ⟩ := (((h.and h3).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    have h6 : σ * θ = 0 := by linarith [h4.symm.trans h5]
    rcases mul_eq_zero.1 h6 with h7 | h7
    · rcases hσ with rfl | rfl <;> norm_num at h7
    · exact hθ h7
  · intro h
    have hw : ‖w‖ = 1 := by
      have h2 : ‖w‖ ^ n = 1 := by
        rw [← norm_pow, h, norm_mul, hb]
        rcases hσ with rfl | rfl <;> simp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h2
    exact ⟨hw, eventually_turningFunction hn hb0 hw hσ h⟩

/-- The arcs between the zeros are short. -/
theorem arc_turningFunction_subset (hn : n ≠ 0) (hb : ‖b‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) :
    arc (turningFunction n b) w ⊆ Metric.closedBall w (2 * Real.pi / n) := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.bot_lt
  have hfin := finite_setOf_pow_eq hn
  set A := arc (turningFunction n b) w
  have hA : IsPreconnected A := isPreconnected_connectedComponentIn
  have hsub : ∀ v ∈ A, ‖v‖ = 1 ∧ (turningFunction n b v = 0 ↔ turningFunction n b w = 0) :=
    fun v hv => connectedComponentIn_subset
      {v | ‖v‖ = 1 ∧ (turningFunction n b v = 0 ↔ turningFunction n b w = 0)} w hv
  have hwA : w ∈ A := mem_connectedComponentIn ⟨hw, Iff.rfl⟩
  intro v hv
  rw [Metric.mem_closedBall]
  by_cases h0 : turningFunction n b w = 0
  · have h1 : v = w := hA.constant_of_mapsTo
      ((hfin b).union (hfin (-b))).isDiscrete (f := id) continuousOn_id
      (fun u hu => (turningFunction_eq_zero_iff hn hb (hsub u hu).1).1 ((hsub u hu).2.2 h0)) hv hwA
    rw [h1, dist_self]
    positivity
  · have him : ∀ u ∈ A, (power n b u).im ≠ 0 := fun u hu h => h0 <| (hsub u hu).2.1 <| by
      rw [turningFunction_eq (by rw [(hsub u hu).1]; norm_num), h]
      simp [softArcsin]
    have hu0 : ∀ u ∈ A, u ≠ 0 := fun u hu =>
      norm_ne_zero_iff.1 (by rw [(hsub u hu).1]; exact one_ne_zero)
    have harg : ContinuousOn (fun u => arg (power n b u)) A := fun u hu =>
      ((continuousAt_arg (.inr (him u hu))).comp
        (contDiffAt_power (hu0 u hu)).continuousAt).continuousWithinAt
    set ζ : ℂ → ℂ := fun u => u * exp (-((arg (power n b u) / n : ℝ) * I))
    have hζ : ContinuousOn ζ A := continuousOn_id.mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (harg.div_const _)).mul continuousOn_const).neg)
    have hmap : MapsTo ζ A {u | u ^ n = b} := fun u hu => by
      have h1 := Complex.norm_mul_exp_arg_mul_I (power n b u)
      rw [norm_power hb (hu0 u hu), Complex.ofReal_one, one_mul] at h1
      have h2 : u ^ n = exp (arg (power n b u) * I) * b := by
        rw [h1, power_of_norm_eq_one (hsub u hu).1, div_mul_cancel₀ _ hb0]
      have h3 : (n : ℂ) * -((arg (power n b u) / n : ℝ) * I) = -(arg (power n b u) * I) := by
        have h4 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        push_cast
        field_simp
      show (u * exp (-((arg (power n b u) / n : ℝ) * I))) ^ n = b
      rw [mul_pow, ← Complex.exp_nat_mul, h3, h2, mul_right_comm, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero, one_mul]
    have hζn : ∀ u ∈ A, ‖ζ u‖ = 1 := fun u hu => by
      have h2 : ‖ζ u‖ ^ n = 1 := by rw [← norm_pow, hmap hu, hb]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h2
    have hback : ∀ u, u = ζ u * exp ((arg (power n b u) / n : ℝ) * I) := fun u => by
      simp only [ζ]
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hconst : ζ v = ζ w := hA.constant_of_mapsTo (hfin b).isDiscrete hζ hmap hv hwA
    have hd : dist v w = ‖exp (I * (arg (power n b v) / n - arg (power n b w) / n : ℝ)) - 1‖ := by
      have h1 : exp (I * (arg (power n b v) / n - arg (power n b w) / n : ℝ)) =
          exp ((arg (power n b v) / n : ℝ) * I) / exp ((arg (power n b w) / n : ℝ) * I) := by
        rw [← Complex.exp_sub]
        push_cast
        ring_nf
      have h2 := Complex.exp_ne_zero ((arg (power n b w) / n : ℝ) * I)
      have h3 : v - w = ζ w * (exp ((arg (power n b v) / n : ℝ) * I) -
          exp ((arg (power n b w) / n : ℝ) * I)) := by
        rw [mul_sub, ← hback w, ← hconst, ← hback v]
      rw [h1, div_sub_one h2, norm_div, Complex.norm_exp_ofReal_mul_I, div_one, dist_eq_norm, h3,
        norm_mul, hζn w hwA, one_mul]
    rw [hd]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [← sub_div, norm_div, Real.norm_natCast, Real.norm_eq_abs]
    have h1 := Complex.arg_le_pi (power n b v)
    have h2 := Complex.arg_le_pi (power n b w)
    have h3 := Complex.neg_pi_lt_arg (power n b v)
    have h4 := Complex.neg_pi_lt_arg (power n b w)
    gcongr
    rw [abs_le]
    constructor <;> linarith

end FurtherProofs.TautFoliation.RimField

end
