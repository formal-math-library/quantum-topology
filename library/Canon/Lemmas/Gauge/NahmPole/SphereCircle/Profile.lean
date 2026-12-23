/-
The profile of a solution of the Kapustin–Witten equations on a sphere times a circle.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The profile of a Nahm pole on a sphere times a circle

On the product of a sphere of curvature `K`, a circle and the interval `[0, 1]` there is a solution
of the Kapustin–Witten equations with a Nahm pole at both ends.  Its coefficients `f`, `h` satisfy
`f' = -f h` and `h' = -(K + f²)`.  Since `h² - f² - 2 K log f` is constant, `-h` as a variable turns
these equations into an integral.  The logarithm makes `y f` less than twice differentiable at the
boundary.

## Main results

* `KapustinWitten.SphereCircle.IsProfile K f h`: the equations and the pole.
* `KapustinWitten.SphereCircle.exists_isProfile`: there are such functions.
* `KapustinWitten.SphereCircle.IsProfile.not_contDiffWithinAt`: `(y f)²` is not of class `C²` up to
  `y = 0`.
-/

open Asymptotics Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace KapustinWitten.SphereCircle

/-! ### The equation by quadrature -/

/-- The function `v ↦ e^(2v) + 2v` is a homeomorphism of the line. -/
def energy : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun v : ℝ => Real.exp (2 * v) + 2 * v)
    (fun a b h => add_lt_add (Real.exp_lt_exp.2 (by linarith)) (by linarith))
    (Continuous.surjective (by fun_prop)
      (tendsto_atTop_mono (fun v => by have := Real.exp_pos (2 * v); linarith :
        ∀ v : ℝ, 2 * v ≤ Real.exp (2 * v) + 2 * v) (tendsto_id.const_mul_atTop two_pos))
      (tendsto_atBot_mono' _ (eventually_atBot.2 ⟨0, fun v hv => by
        have := Real.exp_le_one_iff.2 (by linarith : 2 * v ≤ 0); linarith⟩ :
        ∀ᶠ v : ℝ in atBot, Real.exp (2 * v) + 2 * v ≤ 1 + 2 * v)
        (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot two_pos))))).toHomeomorph

theorem energy_apply (v : ℝ) : energy v = Real.exp (2 * v) + 2 * v := rfl

theorem hasDerivAt_energy (v : ℝ) : HasDerivAt energy (2 * Real.exp (2 * v) + 2) v :=
  (((hasDerivAt_id v).const_mul 2).exp.add ((hasDerivAt_id v).const_mul 2)).congr_deriv (by
    simp; ring)

theorem contDiff_energy_symm : ContDiff ℝ ∞ energy.symm :=
  energy.contDiff_symm_deriv (fun v => by positivity) hasDerivAt_energy
    (((contDiff_const.mul contDiff_id).exp).add (contDiff_const.mul contDiff_id))

/-- The derivative of `p = -h` in terms of `p`. -/
def speed (p : ℝ) : ℝ :=
  1 + Real.exp (2 * energy.symm (p ^ 2))

theorem contDiff_speed : ContDiff ℝ ∞ speed :=
  contDiff_const.add (contDiff_const.mul (contDiff_energy_symm.comp (contDiff_id.pow 2))).exp

theorem speed_pos (p : ℝ) : 0 < speed p :=
  add_pos one_pos (Real.exp_pos _)

theorem speed_neg (p : ℝ) : speed (-p) = speed p := by
  rw [speed, neg_sq, speed]

theorem le_speed (p : ℝ) : (1 + p ^ 2) / 2 ≤ speed p := by
  have h := energy.apply_symm_apply (p ^ 2)
  rw [energy_apply] at h
  have h1 := Real.add_one_le_exp (2 * energy.symm (p ^ 2))
  rw [speed]
  linarith [Real.exp_pos (2 * energy.symm (p ^ 2))]

/-- The time at which `-h` has the value `p`, counted from the middle. -/
def time (p : ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..p, (speed q)⁻¹

theorem continuous_inv_speed : Continuous fun p => (speed p)⁻¹ :=
  contDiff_speed.continuous.inv₀ fun p => (speed_pos p).ne'

theorem hasDerivAt_time (p : ℝ) : HasDerivAt time (speed p)⁻¹ p :=
  (continuous_inv_speed.integral_hasStrictDerivAt 0 p).hasDerivAt

theorem contDiff_time : ContDiff ℝ ∞ time :=
  contDiff_infty_iff_deriv.2 ⟨fun p => (hasDerivAt_time p).differentiableAt, by
    rw [funext fun p => (hasDerivAt_time p).deriv]
    exact contDiff_speed.inv fun p => (speed_pos p).ne'⟩

theorem strictMono_time : StrictMono time :=
  strictMono_of_deriv_pos fun p => by
    rw [(hasDerivAt_time p).deriv]
    exact inv_pos.2 (speed_pos p)

theorem time_neg (p : ℝ) : time (-p) = -time p := by
  have h := intervalIntegral.integral_comp_neg (fun q => (speed q)⁻¹) (a := 0) (b := p)
  simp only [speed_neg, neg_zero] at h
  rw [time, time, h, intervalIntegral.integral_symm]

theorem time_lt (p : ℝ) : time p < Real.pi := by
  have hd (p : ℝ) : HasDerivAt (fun p => 2 * Real.arctan p - time p)
      (2 * (1 / (1 + p ^ 2)) - (speed p)⁻¹) p :=
    ((Real.hasDerivAt_arctan p).const_mul 2).sub (hasDerivAt_time p)
  have h : Monotone fun p => 2 * Real.arctan p - time p :=
    monotone_of_deriv_nonneg (fun p => (hd p).differentiableAt) fun p => by
      rw [(hd p).deriv, sub_nonneg, inv_le_comm₀ (speed_pos p) (by positivity)]
      refine le_trans (le_of_eq ?_) (le_speed p)
      field_simp
  have h0 : time 0 = 0 := intervalIntegral.integral_same
  rcases le_or_gt p 0 with hp | hp
  · exact ((strictMono_time.monotone hp).trans h0.le).trans_lt Real.pi_pos
  · have h1 := h hp.le
    simp only [Real.arctan_zero, h0] at h1
    linarith [Real.arctan_lt_pi_div_two p]

/-- Half the length of the interval on which the solution lives. -/
def halfLength : ℝ := ⨆ p, time p

theorem bddAbove_range_time : BddAbove (range time) :=
  ⟨Real.pi, forall_mem_range.2 fun p => (time_lt p).le⟩

theorem range_time : range time = Ioo (-halfLength) halfLength := by
  have h (p : ℝ) : time p < halfLength :=
    (strictMono_time (lt_add_one p)).trans_le (le_ciSup bddAbove_range_time (p + 1))
  refine Subset.antisymm (forall_mem_range.2 fun p => ⟨?_, h p⟩) fun s hs => ?_
  · rw [neg_lt, ← time_neg]
    exact h _
  · obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup (neg_lt.1 hs.1)
    obtain ⟨b, hb⟩ := exists_lt_of_lt_ciSup hs.2
    exact mem_range_of_exists_le_of_exists_ge contDiff_time.continuous
      ⟨-a, by rw [time_neg]; linarith⟩ ⟨b, hb.le⟩

theorem halfLength_pos : 0 < halfLength := by
  have h : (0 : ℝ) ∈ Ioo (-halfLength) halfLength :=
    range_time ▸ ⟨0, intervalIntegral.integral_same⟩
  exact h.2

theorem isOpenEmbedding_time : Topology.IsOpenEmbedding time :=
  ⟨strictMono_time.isEmbedding_of_ordConnected (range_time ▸ ordConnected_Ioo),
    range_time ▸ isOpen_Ioo⟩

/-- The homeomorphism from the line onto the interval. -/
def timeHomeomorph : OpenPartialHomeomorph ℝ ℝ :=
  isOpenEmbedding_time.toOpenPartialHomeomorph time

theorem mem_target {s : ℝ} : s ∈ timeHomeomorph.target ↔ s ∈ Ioo (-halfLength) halfLength := by
  simp [timeHomeomorph, ← range_time]

/-- The function `p = -h` of the time, continued by zero. -/
def position : ℝ → ℝ :=
  (Ioo (-halfLength) halfLength).indicator timeHomeomorph.symm

theorem time_position {s : ℝ} (hs : s ∈ Ioo (-halfLength) halfLength) : time (position s) = s := by
  rw [position, indicator_of_mem hs]
  exact timeHomeomorph.right_inv (mem_target.2 hs)

theorem position_time (p : ℝ) : position (time p) = p := by
  rw [position, indicator_of_mem (range_time ▸ mem_range_self p)]
  exact isOpenEmbedding_time.toOpenPartialHomeomorph_left_inv time

theorem contDiffAt_position {s : ℝ} (hs : s ∈ Ioo (-halfLength) halfLength) :
    ContDiffAt ℝ ∞ position s :=
  (timeHomeomorph.contDiffAt_symm_deriv (inv_pos.2 (speed_pos (timeHomeomorph.symm s))).ne'
    (mem_target.2 hs) (hasDerivAt_time _) contDiff_time.contDiffAt).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ hs => indicator_of_mem hs _)

theorem hasDerivAt_position {s : ℝ} (hs : s ∈ Ioo (-halfLength) halfLength) :
    HasDerivAt position (speed (position s)) s := by
  have h := HasDerivAt.of_local_left_inverse (contDiffAt_position hs).continuousAt
    (hasDerivAt_time (position s)) (inv_pos.2 (speed_pos _)).ne'
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun s hs => time_position hs)
  rwa [inv_inv] at h

theorem position_neg (s : ℝ) : position (-s) = -position s := by
  by_cases hs : s ∈ Ioo (-halfLength) halfLength
  · conv_lhs => rw [← time_position hs, ← time_neg, position_time]
  · rw [position, indicator_of_notMem hs, neg_zero]
    exact indicator_of_notMem (fun h => hs ⟨neg_lt.1 h.2, neg_lt_neg_iff.1 h.1⟩) _

/-- The logarithm of the tangential coefficient. -/
def exponent (s : ℝ) : ℝ :=
  energy.symm (position s ^ 2)

theorem exp_exponent (s : ℝ) :
    Real.exp (2 * exponent s) + 2 * exponent s = position s ^ 2 :=
  energy.apply_symm_apply _

theorem speed_position (s : ℝ) : speed (position s) = 1 + Real.exp (exponent s) ^ 2 := by
  rw [← Real.exp_nat_mul]
  rfl

theorem exponent_neg (s : ℝ) : exponent (-s) = exponent s := by
  rw [exponent, position_neg, neg_sq, exponent]

theorem contDiffAt_exponent {s : ℝ} (hs : s ∈ Ioo (-halfLength) halfLength) :
    ContDiffAt ℝ ∞ exponent s :=
  contDiff_energy_symm.contDiffAt.comp s ((contDiffAt_position hs).pow 2)

theorem hasDerivAt_exponent {s : ℝ} (hs : s ∈ Ioo (-halfLength) halfLength) :
    HasDerivAt exponent (position s) s := by
  have h := (hasDerivAt_energy (exponent s)).comp s
    ((contDiffAt_exponent hs).differentiableAt (by simp)).hasDerivAt
  have h1 := h.unique (((hasDerivAt_position hs).pow 2).congr_of_eventuallyEq
    (Eventually.of_forall exp_exponent))
  rw [speed_position, ← Real.exp_nat_mul] at h1
  refine ((contDiffAt_exponent hs).differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
  have h2 := Real.exp_pos (2 * exponent s)
  push_cast at h1
  refine mul_left_cancel₀ (by positivity : 2 * Real.exp (2 * exponent s) + 2 ≠ 0) (h1.trans ?_)
  ring

/-! ### The pole -/

theorem nonneg_of_deriv {H H' : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (h0 : Tendsto H (𝓝[>] 0) (𝓝 0))
    (hd : ∀ r ∈ Ioc 0 x, HasDerivAt H (H' r) r) (hH : ∀ r ∈ Ioc 0 x, 0 ≤ H' r) : 0 ≤ H x := by
  refine le_of_tendsto h0 (mem_of_superset (Ioo_mem_nhdsGT hx) fun a ha => ?_)
  have hs : Icc a x ⊆ Ioc 0 x := fun r hr => ⟨ha.1.trans_le hr.1, hr.2⟩
  refine monotoneOn_of_deriv_nonneg (convex_Icc a x)
    (fun r hr => (hd r (hs hr)).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (hs (interior_subset hr))).differentiableAt.differentiableWithinAt)
    (fun r hr => ?_) (left_mem_Icc.2 ha.2.le) (right_mem_Icc.2 ha.2.le) ha.2.le
  rw [(hd r (hs (interior_subset hr))).deriv]
  exact hH r (hs (interior_subset hr))

theorem tendsto_position : Tendsto position (𝓝[>] (-halfLength)) atBot := by
  refine tendsto_atBot.2 fun b => ?_
  have hb : time b ∈ Ioo (-halfLength) halfLength := range_time ▸ mem_range_self b
  refine mem_of_superset (Ioo_mem_nhdsGT hb.1) fun s hs => ?_
  refine strictMono_time.le_iff_le.1 ?_
  rw [time_position ⟨hs.1, hs.2.trans hb.2⟩]
  exact hs.2.le

theorem tendsto_exp_neg_exponent :
    Tendsto (fun s => Real.exp (-exponent s)) (𝓝[>] (-halfLength)) (𝓝 0) := by
  simp only [Real.exp_neg]
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun s => ?_)
    ((tendsto_neg_atBot_atTop.comp tendsto_position).atTop_div_const two_pos))
  have h := exp_exponent s
  have h1 := Real.add_one_le_exp (2 * exponent s)
  have h2 : Real.exp (2 * exponent s) = Real.exp (exponent s) ^ 2 := by
    rw [← Real.exp_nat_mul]
    rfl
  change -position s / 2 ≤ _
  nlinarith [Real.exp_pos (exponent s)]

/-- Up to the middle the normal and the tangential coefficient differ by at most two. -/
theorem abs_position_add_le {s : ℝ} (hs : s ∈ Ioc (-halfLength) 0) :
    |-position s - Real.exp (exponent s)| ≤ 2 := by
  have h0 : time (position s) ≤ time 0 := by
    rw [time_position ⟨hs.1, hs.2.trans_lt halfLength_pos⟩, time, intervalIntegral.integral_same]
    exact hs.2
  have h1 : position s ≤ 0 := strictMono_time.le_iff_le.1 h0
  have h2 := exp_exponent s
  have h3 : Real.exp (2 * exponent s) = Real.exp (exponent s) ^ 2 := by
    rw [← Real.exp_nat_mul]
    rfl
  have h4 := Real.add_one_le_exp (exponent s)
  have h5 := Real.exp_pos (exponent s)
  have h6 : -(1 / 2) ≤ exponent s := by
    by_contra! h
    have := Real.exp_le_one_iff.2 (by linarith : 2 * exponent s ≤ 0)
    nlinarith [sq_nonneg (position s)]
  rw [abs_le]
  constructor <;> nlinarith

/-- The tangential coefficient has the pole `1 / x`, with `x` the distance from the end. -/
theorem abs_exp_exponent_sub_le {x : ℝ} (hx : x ∈ Ioc 0 halfLength) :
    |Real.exp (exponent (x - halfLength)) - x⁻¹| ≤ 2 * Real.exp (2 * halfLength) := by
  let G (r : ℝ) : ℝ := Real.exp (-exponent (r - halfLength))
  let a (r : ℝ) : ℝ := -position (r - halfLength) - Real.exp (exponent (r - halfLength))
  have hm {r : ℝ} (hr : r ∈ Ioc 0 x) : r - halfLength ∈ Ioc (-halfLength) 0 :=
    ⟨by linarith [hr.1], by linarith [hr.2, hx.2]⟩
  have ha {r : ℝ} (hr : r ∈ Ioc 0 x) : -2 ≤ a r ∧ a r ≤ 2 := abs_le.1 (abs_position_add_le (hm hr))
  have hG (r : ℝ) : 0 < G r := Real.exp_pos _
  have hd {r : ℝ} (hr : r ∈ Ioc 0 x) : HasDerivAt G (1 + a r * G r) r := by
    have h := ((hasDerivAt_exponent ⟨(hm hr).1, (hm hr).2.trans_lt halfLength_pos⟩).comp_sub_const
      r halfLength).neg.exp
    refine h.congr_deriv ?_
    change G r * _ = _
    have h1 : Real.exp (exponent (r - halfLength)) * G r = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination h1
  have hl : Tendsto (fun r => r - halfLength) (𝓝[>] 0) (𝓝[>] (-halfLength)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.sub continuous_const).tendsto' _ _ (zero_sub _)),
      mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) => by
        change -halfLength < r - halfLength
        linarith⟩
  have h0 : Tendsto G (𝓝[>] 0) (𝓝 0) := tendsto_exp_neg_exponent.comp hl
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he (c : ℝ) : Tendsto (fun r : ℝ => Real.exp (c * r)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id).rexp.tendsto' _ _ (by simp))
  have h1 : 0 ≤ Real.exp (2 * x) * G x - x := by
    refine nonneg_of_deriv hx.1 (H := fun r => Real.exp (2 * r) * G r - r) ?_
      (fun r hr => ((((hasDerivAt_id r).const_mul 2).exp).mul (hd hr)).sub (hasDerivAt_id r))
      fun r hr => ?_
    · simpa using ((he 2).mul h0).sub hi
    · have h1 := Real.add_one_le_exp (2 * r)
      have h2 : 0 ≤ (2 + a r) * G r := mul_nonneg (by linarith [(ha hr).1]) (hG r).le
      simp only [id]
      nlinarith [hr.1]
  have h2 : 0 ≤ x - Real.exp (-2 * x) * G x := by
    refine nonneg_of_deriv hx.1 (H := fun r => r - Real.exp (-2 * r) * G r) ?_
      (fun r hr => (hasDerivAt_id r).sub ((((hasDerivAt_id r).const_mul (-2)).exp).mul (hd hr)))
      fun r hr => ?_
    · simpa using hi.sub ((he (-2)).mul h0)
    · have h1 := Real.exp_le_one_iff.2 (by linarith [hr.1] : -2 * r ≤ 0)
      have h2 : 0 ≤ (2 - a r) * G r := mul_nonneg (by linarith [(ha hr).2]) (hG r).le
      simp only [id]
      nlinarith [Real.exp_pos (-2 * r)]
  have hE : Real.exp (exponent (x - halfLength)) * G x = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE0 := Real.exp_pos (exponent (x - halfLength))
  set E := Real.exp (exponent (x - halfLength))
  have h3 : x * E ≤ Real.exp (2 * x) := by
    have h : E * (Real.exp (2 * x) * G x - x) = Real.exp (2 * x) - x * E := by
      linear_combination Real.exp (2 * x) * hE
    linarith [mul_nonneg hE0.le h1]
  have h4 : Real.exp (-2 * x) ≤ x * E := by
    have h : E * (x - Real.exp (-2 * x) * G x) = x * E - Real.exp (-2 * x) := by
      linear_combination -Real.exp (-2 * x) * hE
    linarith [mul_nonneg hE0.le h2]
  have h5 := Real.add_one_le_exp (-2 * x)
  have h6 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have h7 : Real.exp (2 * x) ≤ Real.exp (2 * halfLength) := Real.exp_le_exp.2 (by linarith [hx.2])
  have h8 := Real.one_le_exp (by linarith [halfLength_pos] : 0 ≤ 2 * halfLength)
  have h9 : |x * E - 1| ≤ x * (2 * Real.exp (2 * halfLength)) := by
    have h10 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (2 * x)).le
    have h11 := mul_le_mul_of_nonneg_left h7 hx.1.le
    have h12 := mul_le_mul_of_nonneg_left h8 hx.1.le
    rw [abs_le]
    constructor <;> linarith
  rw [show E - x⁻¹ = x⁻¹ * (x * E - 1) by field_simp [hx.1.ne'], abs_mul, abs_inv,
    abs_of_pos hx.1]
  exact (inv_mul_le_iff₀ hx.1).2 h9

/-! ### The profile -/

/-- The coefficients `f`, `h` of a solution on the product of a sphere of curvature `K`, a circle
and the interval: `f' = -f h` and `h' = -(K + f²)`, with the pole `1 / y` at `y = 0` and its mirror
image at `y = 1`. -/
structure IsProfile (K : ℝ) (f h : ℝ → ℝ) : Prop where
  pos : 0 < K
  pos_left : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < f y
  contDiffOn_left : ContDiffOn ℝ ∞ f (Ioo 0 1)
  contDiffOn_right : ContDiffOn ℝ ∞ h (Ioo 0 1)
  hasDerivAt_left : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(f y * h y)) y
  hasDerivAt_right : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt h (-(K + f y ^ 2)) y
  symm_left : ∀ y, f (1 - y) = f y
  symm_right : ∀ y, h (1 - y) = -h y
  exists_bound : ∃ C, ∀ y ∈ Ioc (0 : ℝ) (1 / 2), |f y - y⁻¹| ≤ C ∧ |h y - y⁻¹| ≤ C
  exists_log : ∃ c, ∀ y ∈ Ioo (0 : ℝ) 1, h y ^ 2 = f y ^ 2 + 2 * K * Real.log (f y) + c

/-- **There is a profile**, for some curvature. -/
theorem exists_isProfile : ∃ K f h, IsProfile K f h := by
  have h0 := halfLength_pos
  let s (y : ℝ) : ℝ := halfLength * (2 * y - 1)
  have hs {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : s y ∈ Ioo (-halfLength) halfLength :=
    ⟨by simp only [s]; nlinarith [hy.1], by simp only [s]; nlinarith [hy.2]⟩
  have hd (y : ℝ) : HasDerivAt s (2 * halfLength) y :=
    ((((hasDerivAt_id y).const_mul 2).sub_const 1).const_mul halfLength).congr_deriv (by simp; ring)
  have hc : ContDiff ℝ ∞ s :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hn (y : ℝ) : s (1 - y) = -s y := by simp only [s]; ring
  refine ⟨4 * halfLength ^ 2, fun y => 2 * halfLength * Real.exp (exponent (s y)),
    fun y => -(2 * halfLength * position (s y)), by positivity, fun y _ => by positivity,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y => ?_, fun y => ?_,
    ⟨2 * halfLength * (2 + 2 * Real.exp (2 * halfLength)), fun y hy => ?_⟩,
    ⟨-(8 * halfLength ^ 2 * Real.log (2 * halfLength)), fun y hy => ?_⟩⟩
  · exact (contDiffAt_const.mul ((contDiffAt_exponent (hs hy)).comp y hc.contDiffAt).exp)
      |>.contDiffWithinAt
  · exact (contDiffAt_const.mul ((contDiffAt_position (hs hy)).comp y hc.contDiffAt)).neg
      |>.contDiffWithinAt
  · exact ((((hasDerivAt_exponent (hs hy)).comp y (hd y)).exp).const_mul _).congr_deriv (by
      simp only [comp_apply]; ring)
  · exact ((((hasDerivAt_position (hs hy)).comp y (hd y))).const_mul _).neg.congr_deriv (by
      rw [speed_position]; ring)
  · rw [hn, exponent_neg]
  · rw [hn, position_neg]
    ring
  · have hx : 2 * halfLength * y ∈ Ioc 0 halfLength :=
      ⟨by have := hy.1; positivity, by nlinarith [hy.2]⟩
    have hsx : s y = 2 * halfLength * y - halfLength := by simp only [s]; ring
    have h1 := abs_exp_exponent_sub_le hx
    have h2 := abs_position_add_le (s := s y) ⟨by rw [hsx]; linarith [hx.1], by
      rw [hsx]; linarith [hx.2]⟩
    rw [← hsx] at h1
    have h3 : y⁻¹ = 2 * halfLength * (2 * halfLength * y)⁻¹ := by
      have := hy.1.ne'
      field_simp
    have h4 := abs_add_le (-position (s y) - Real.exp (exponent (s y)))
      (Real.exp (exponent (s y)) - (2 * halfLength * y)⁻¹)
    rw [sub_add_sub_cancel] at h4
    constructor
    · rw [h3, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * halfLength)]
      gcongr
      linarith
    · rw [h3, ← mul_neg, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * halfLength)]
      gcongr
      linarith
  · have h1 := exp_exponent (s y)
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp, neg_sq, mul_pow, mul_pow,
      mul_pow, mul_pow, ← Real.exp_nat_mul, ← h1]
    push_cast
    ring

/-- **The pole has a logarithm**: `(y f)²` is not twice continuously differentiable up to
`y = 0`. -/
theorem IsProfile.not_contDiffWithinAt {K : ℝ} {f h : ℝ → ℝ} (hf : IsProfile K f h) {w : ℝ → ℝ}
    (hw : ∀ᶠ y in 𝓝[>] 0, w y = (y * f y) ^ 2) : ¬ ContDiffWithinAt ℝ 2 w (Ici 0) 0 := by
  intro hc
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨c, hlog⟩ := hf.exists_log
  have hi : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hyf : Tendsto (fun y => y * f y) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (mem_of_superset (Ioc_mem_nhdsGT one_half_pos) fun y hy => ?_)
      (by simpa using hi.mul_const C))
    have h1 : y * f y - 1 = y * (f y - y⁻¹) := by field_simp [hy.1.ne']
    change ‖y * f y - 1‖ ≤ y * C
    rw [h1, norm_mul, Real.norm_of_nonneg hy.1.le]
    exact mul_le_mul_of_nonneg_left (hC y hy).1 hy.1.le
  have hw0 : w 0 = 1 := tendsto_nhds_unique
    (hc.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (by simpa using (hyf.pow 2).congr' (hw.mono fun y hy => hy.symm))
  obtain ⟨u, hu, h0u, hlu⟩ := (hc.log (by simp [hw0])).contDiffOn' le_rfl (by simp)
  obtain ⟨r, hr : 0 < r, hru⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds h0u)) hw)
      (Ioc_mem_nhdsGT (one_half_pos (α := ℝ))))
  let l (y : ℝ) : ℝ := Real.log (w y)
  have hl : ContDiffOn ℝ 2 l (Icc 0 r) := hlu.mono fun y hy => ⟨Or.inr hy.1, by
    rcases hy.1.eq_or_lt with rfl | h0
    · exact h0u
    · exact (hru ⟨h0, hy.2⟩).1.1⟩
  let D (y : ℝ) : ℝ := derivWithin l (Icc 0 r) y
  have hD : ContDiffOn ℝ 1 D (Icc 0 r) := hl.derivWithin (uniqueDiffOn_Icc hr) le_rfl
  have ht {g : ℝ → ℝ} {n : ℕ} (hg : ContDiffOn ℝ (n + 1) g (Icc 0 r)) :
      (fun y => g y - taylorWithinEval g n (Icc 0 r) 0 y) =O[𝓝[>] 0] fun y => y ^ (n + 1) := by
    obtain ⟨M, hM⟩ := exists_taylor_mean_remainder_bound hr.le hg
    refine .of_bound M (mem_of_superset (Ioo_mem_nhdsGT hr) fun y hy => ?_)
    have h1 := hM y ⟨hy.1.le, hy.2.le⟩
    rwa [sub_zero, ← Real.norm_of_nonneg (pow_nonneg hy.1.le (n + 1))] at h1
  have t1 : (fun y => l y - y * D 0) =O[𝓝[>] 0] fun y => y ^ 2 := by
    simpa [taylorWithinEval_succ, iteratedDerivWithin_one, l, hw0] using ht (n := 1) hl
  have t2 : (fun y => D y - D 0) =O[𝓝[>] 0] fun y => y := by
    simpa using ht (n := 0) hD
  have hmem {y : ℝ} (hy : y ∈ Ioo 0 r) : y ∈ Ioo (0 : ℝ) 1 ∧ w y = (y * f y) ^ 2 :=
    have h1 := hru ⟨hy.1, hy.2.le⟩
    ⟨⟨hy.1, h1.2.2.trans_lt one_half_lt_one⟩, h1.1.2⟩
  have hly {y : ℝ} (hy : y ∈ Ioo 0 r) : l y = 2 * Real.log y + 2 * Real.log (f y) := by
    simp only [l, (hmem hy).2, Real.log_pow,
      Real.log_mul hy.1.ne' (hf.pos_left y (hmem hy).1).ne']
    push_cast
    ring
  have hval : ∀ᶠ y in 𝓝[>] 0, 2 * K * (y ^ 2 * Real.log y) - 2 * (y * D 0) =
      (Real.exp (l y) - 1 - l y) + (l y - y * D 0) + y * (D y - D 0) - (y * D y) ^ 2 / 4 +
        K * (y ^ 2 * l y) + c * y ^ 2 := by
    refine mem_of_superset (Ioo_mem_nhdsGT hr) fun y hy => ?_
    obtain ⟨hy1, hwy⟩ := hmem hy
    have hfy := hf.pos_left y hy1
    have hDy : D y = 2 * y⁻¹ - 2 * h y := by
      have h1 := ((Real.hasDerivAt_log hy.1.ne').const_mul 2).add
        (((hf.hasDerivAt_left y hy1).log hfy.ne').const_mul 2)
      refine (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).trans
        ((h1.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ => hly)).deriv
          |>.trans ?_)
      field_simp
      ring
    have hel : Real.exp (l y) = (y * f y) ^ 2 := by
      rw [← hwy, Real.exp_log (hwy ▸ by have := hy.1; positivity)]
    have hyD : y * D y = 2 - 2 * (y * h y) := by
      rw [hDy]
      field_simp [hy.1.ne']
    change 2 * K * (y ^ 2 * Real.log y) - 2 * (y * D 0) = _
    rw [hel, hyD, hly hy]
    linear_combination y ^ 2 * hlog y hy1 - hyD
  have t3 : Tendsto l (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hc.continuousWithinAt.tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)).log (by simp [hw0])
    rwa [hw0, Real.log_one] at h1
  have t4 : (fun y => 2 * K * (y ^ 2 * Real.log y) - 2 * (y * D 0)) =O[𝓝[>] 0] fun y => y ^ 2 := by
    have o : (fun y : ℝ => y ^ 2) =O[𝓝[>] 0] fun y => y := by
      simpa [sq] using (hi.isBigO_one ℝ).mul (isBigO_refl (fun y : ℝ => y) _)
    have t5 : l =O[𝓝[>] 0] fun y => y := by
      simpa [mul_comm (D 0)] using (t1.trans o).add (isBigO_const_mul_self (D 0) (fun y => y) _)
    have t6 : D =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
      simpa using (t2.trans (hi.isBigO_one ℝ)).add (isBigO_const_const (D 0) one_ne_zero _)
    have s1 : (fun y => Real.exp (l y) - 1 - l y) =O[𝓝[>] 0] fun y => y ^ 2 := by
      simpa [comp_def, Finset.sum_range_succ, sub_add_eq_sub_sub] using
        ((Real.exp_sub_sum_range_isBigO_pow 2).comp_tendsto t3).trans (t5.pow 2)
    have s3 : (fun y => y * (D y - D 0)) =O[𝓝[>] 0] fun y => y ^ 2 := by
      simpa [sq] using (isBigO_refl (fun y : ℝ => y) _).mul t2
    have s4 : (fun y => (y * D y) ^ 2 / 4) =O[𝓝[>] 0] fun y => y ^ 2 := by
      simpa [div_eq_inv_mul] using
        (((isBigO_refl (fun y : ℝ => y) _).mul t6).pow 2).const_mul_left (4⁻¹ : ℝ)
    have s5 : (fun y => K * (y ^ 2 * l y)) =O[𝓝[>] 0] fun y => y ^ 2 := by
      simpa using ((isBigO_refl (fun y : ℝ => y ^ 2) _).mul (t3.isBigO_one ℝ)).const_mul_left K
    exact (((((s1.add t1).add s3).sub s4).add s5).add (isBigO_const_mul_self c _ _)).congr'
      (hval.mono fun y hy => hy.symm) EventuallyEq.rfl
  obtain ⟨M, hM⟩ := t4.bound
  have h0 : D 0 = 0 := by
    have h1 : Tendsto (fun y => 2 * K * (y * Real.log y) - 2 * D 0) (𝓝[>] 0)
        (𝓝 (2 * K * (0 * Real.log 0) - 2 * D 0)) := tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul Real.continuous_mul_log).sub continuous_const).continuousAt.tendsto
    have h2 : Tendsto (fun y => 2 * K * (y * Real.log y) - 2 * D 0) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hi.const_mul M)
      filter_upwards [hM, self_mem_nhdsWithin] with y hy (h0 : 0 < y)
      rw [show 2 * K * (y ^ 2 * Real.log y) - 2 * (y * D 0) =
        y * (2 * K * (y * Real.log y) - 2 * D 0) by ring, norm_mul, norm_pow,
        Real.norm_of_nonneg h0.le] at hy
      exact le_of_mul_le_mul_left (hy.trans_eq (by ring)) h0
    simpa using tendsto_nhds_unique h1 h2
  rw [h0] at hM
  have h1 : ∀ᶠ y : ℝ in 𝓝[>] 0, 2 * K * Real.log y < -M :=
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (mul_pos two_pos hf.pos)).eventually_lt_atBot _
  obtain ⟨y, h2, h3, h4 : 0 < y⟩ := (hM.and (h1.and self_mem_nhdsWithin)).exists
  rw [mul_zero, mul_zero, sub_zero, mul_left_comm, norm_mul, norm_pow, Real.norm_of_nonneg h4.le,
    mul_comm] at h2
  have h5 := le_of_mul_le_mul_right h2 (by positivity)
  linarith [neg_abs_le (2 * K * Real.log y), Real.norm_eq_abs (2 * K * Real.log y)]

end KapustinWitten.SphereCircle
