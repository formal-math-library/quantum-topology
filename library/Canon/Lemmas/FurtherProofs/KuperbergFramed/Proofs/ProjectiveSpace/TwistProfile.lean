/-
The functions by which the torus is glued to itself along one fibre.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Space
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Fin.Basic

/-!
# The profile of a twist

A smooth function on the line which changes steeply by a multiple of the logarithm of `64`. So a
circle which is moved by it along the fibres runs around them a number of times, and it crosses a
given circle that often.

## Main definitions

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.IsTwist`: the functions by which the torus can be
  glued to itself.
* `FurtherProofs.KuperbergFramed.ProjectiveSpace.IsTwistProfile`: such functions with the points
  where the two circles cross.

## Main results

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.exists_isTwistProfile`: functions which fall.
* `FurtherProofs.KuperbergFramed.ProjectiveSpace.IsTwistProfile.comp_neg`: functions which rise.
-/

open Set Real Filter Topology
open Kuperberg.SphereCircle (logRate logRate_pos)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- The smooth function `G` is a multiple of the logarithm of `64` away from `0`. -/
structure IsTwist (G : ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The values away from `0`. -/
  exp_eq_one : ∀ t, 1 / 7 ≤ |t| → Circle.exp (G t / logRate) = 1

/-- The circle of radius `8`, moved by the function `G`, crosses the circle of radius `7` over the
points `x i`, which stand in their order. -/
structure IsTwistProfile {d : ℕ} (G : ℝ → ℝ) (x : Fin d → ℝ) : Prop extends IsTwist G where
  /-- The points where the ratio of the radii is the one of a crossing. -/
  exp_iff : ∀ t, (∃ m : ℤ, exp (G t) * 8 = 64 ^ m * 7) ↔ ∃ i, x i = t
  /-- The points are in their order. -/
  strictMono : StrictMono x

theorem log_bounds : 0 < log 56 ∧ log 56 < log 64 :=
  ⟨log_pos (by norm_num), log_lt_log (by norm_num) (by norm_num)⟩

theorem log_div_logRate : log 64 / logRate = 2 * π := by
  have : log 64 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [logRate]
  field_simp

variable {G : ℝ → ℝ} {d : ℕ} {x : Fin d → ℝ}

/-- The function is constant away from `0`. -/
theorem IsTwist.deriv_eq_zero (h : IsTwist G) {t : ℝ} (ht : 1 / 7 < |t|) : deriv G t = 0 := by
  have h1 : HasDerivAt (fun s => Complex.exp ((G s / logRate : ℝ) * Complex.I)) _ t :=
    (((h.contDiff.differentiable (by simp) t).hasDerivAt.div_const logRate).ofReal_comp.mul_const
      Complex.I).cexp
  have h2 : (fun s => Complex.exp ((G s / logRate : ℝ) * Complex.I)) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with s hs
    rw [← Circle.coe_exp, h.exp_eq_one s hs.le, Circle.coe_one]
  have h3 := h1.deriv.symm.trans (h2.deriv_eq.trans (deriv_const t 1))
  simpa [Complex.exp_ne_zero, logRate_pos.ne'] using h3

/-- The values of the function at the crossings. -/
theorem exp_mul_eight_iff {a : ℝ} {m : ℤ} :
    exp a * 8 = 64 ^ m * 7 ↔ a = log 56 + (m - 1) * log 64 := by
  have h1 : exp (log 56 + (m - 1) * log 64) * 8 = 64 ^ m * 7 := by
    rw [exp_add, exp_log (by norm_num), mul_comm _ (log 64), exp_mul, exp_log (by norm_num),
      ← Int.cast_one, ← Int.cast_sub, rpow_intCast, zpow_sub_one₀ (by norm_num)]
    ring
  rw [← h1, mul_left_inj' (by norm_num), exp_eq_exp]

/-- The crossings are near `0`. -/
theorem IsTwistProfile.abs_point_lt (h : IsTwistProfile G x) (i : Fin d) : |x i| < 1 / 7 := by
  by_contra hc
  obtain ⟨m, hm⟩ := (h.exp_iff _).2 ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (h.exp_eq_one _ (not_lt.1 hc))
  rw [← log_div_logRate, mul_div_assoc', div_left_inj' logRate_pos.ne'] at hn
  rw [exp_mul_eight_iff, hn] at hm
  obtain ⟨h56, h64⟩ := log_bounds
  have h1 : (0 : ℝ) < n - (m - 1) := by
    by_contra h0
    nlinarith
  have h2 : (n - (m - 1) : ℝ) < 1 := by
    by_contra h0
    nlinarith
  have h3 : 0 < n - (m - 1) := by exact_mod_cast h1
  have h4 : n - (m - 1) < 1 := by exact_mod_cast h2
  omega

/-- The function with the opposite slopes. -/
theorem IsTwistProfile.comp_neg (h : IsTwistProfile G x) :
    IsTwistProfile (fun t => G (-t)) fun i => -x i.rev where
  contDiff := h.contDiff.comp contDiff_neg
  exp_eq_one t ht := h.exp_eq_one _ (by rwa [abs_neg])
  exp_iff t := (h.exp_iff _).trans <| Fin.rev_surjective.exists.trans <|
    exists_congr fun _ => neg_eq_iff_eq_neg.symm
  strictMono _ _ hij := neg_lt_neg (h.strictMono (Fin.rev_lt_rev.2 hij))

/-- The smooth step has positive slope inside the unit interval. -/
theorem deriv_smoothTransition_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) :
    0 < deriv smoothTransition x := by
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have hd : HasDerivAt smoothTransition _ x := (hg x).div ((hg x).add
    ((hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1))) (smoothTransition.pos_denom x).ne'
  have hp := expNegInvGlue.pos_of_pos h₀
  have hq := expNegInvGlue.pos_of_pos (sub_pos.2 h₁)
  have e₁ : 0 < x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue (1 - x) := by positivity
  have e₂ : 0 ≤ (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * expNegInvGlue x := by positivity
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos (smoothTransition.pos_denom x) 2)
  show 0 < _ * (expNegInvGlue x + expNegInvGlue (1 - x)) - expNegInvGlue x * (_ + _)
  nlinarith

/-- The smooth step takes every value between `0` and `1` at one point. -/
theorem exists_smoothTransition_eq {c : ℝ} (h₀ : 0 < c) (h₁ : c < 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ s, smoothTransition s = c ↔ s = t := by
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one smoothTransition.continuous.continuousOn
    (show c ∈ Icc (smoothTransition 0) (smoothTransition 1) by
      rw [smoothTransition.zero, smoothTransition.one]; exact ⟨h₀.le, h₁.le⟩)
  have h2 : ∀ s, smoothTransition s = smoothTransition t → s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    constructor
    · by_contra hc
      rw [smoothTransition.zero_of_nonpos (not_lt.1 hc)] at hs
      exact h₀.ne hs
    · by_contra hc
      rw [smoothTransition.one_of_one_le (not_lt.1 hc)] at hs
      exact h₁.ne' hs
  have h3 : StrictMonoOn smoothTransition (Ioo 0 1) := strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    smoothTransition.continuous.continuousOn fun x hx => by
      rw [interior_Ioo] at hx
      exact deriv_smoothTransition_pos hx.1 hx.2
  exact ⟨t, h2 t rfl, fun s => ⟨fun hs => h3.injOn (h2 s hs) (h2 t rfl) hs, fun hs => by rw [hs]⟩⟩

/-- **There are functions which fall** by any number of periods, and steeply at the crossings. -/
theorem exists_isTwistProfile (d : ℕ) [NeZero d] : ∃ (G : ℝ → ℝ) (x : Fin d → ℝ),
    IsTwistProfile G x ∧ (∀ i, deriv G (x i) ≤ -3) ∧ G (-1) = d * log 64 ∧ G 1 = 0 := by
  obtain ⟨h56, h64⟩ := log_bounds
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hL : 0 < d * log 64 := by nlinarith
  -- the values at the crossings
  let c : Fin d → ℝ := fun i => log 56 + (d - 1 - (i : ℕ)) * log 64
  have hc : ∀ i, c i ∈ Ioo 0 (d * log 64) := fun i => by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
    have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    constructor <;> simp only [c] <;> nlinarith
  have h1 : ∀ i, ∃ t ∈ Ioo (0 : ℝ) 1, ∀ s, smoothTransition s = 1 - c i / (d * log 64) ↔ s = t :=
    fun i => exists_smoothTransition_eq (sub_pos.2 ((div_lt_one hL).2 (hc i).2))
      (sub_lt_self _ (div_pos (hc i).1 hL))
  choose t ht hs using h1
  have hlt : StrictMono t := fun i j hij => by
    by_contra hle
    have h2 := smoothTransition.monotone (not_lt.1 hle)
    rw [(hs i _).2 rfl, (hs j _).2 rfl, sub_le_sub_iff_left, div_le_div_iff_of_pos_right hL] at h2
    have h3 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    simp only [c] at h2
    nlinarith
  have hd := fun i => deriv_smoothTransition_pos (ht i).1 (ht i).2
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => deriv smoothTransition (t i)
  obtain ⟨w, hw, hw7, hwd⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 7 ∧
      ∀ i, w ≤ log 64 * deriv smoothTransition (t i) / 6 := by
    refine ⟨min (1 / 7) (log 64 * deriv smoothTransition (t i₀) / 6), lt_min (by norm_num)
      (div_pos (mul_pos (by linarith) (hd i₀)) (by norm_num)), min_le_left _ _, fun i =>
        (min_le_right _ _).trans ?_⟩
    have := hi₀ i
    gcongr
  let G : ℝ → ℝ := fun s => d * log 64 * (1 - smoothTransition ((s + w) / (2 * w)))
  have hG : ∀ s, HasDerivAt G
      (d * log 64 * -(deriv smoothTransition ((s + w) / (2 * w)) * (1 / (2 * w)))) s := fun s =>
    ((HasDerivAt.comp s ((smoothTransition.contDiff (n := 1)).differentiable
      (by simp) _).hasDerivAt (((hasDerivAt_id s).add_const w).div_const (2 * w))).const_sub
        1).const_mul (d * log 64)
  have hG0 : ∀ s, 1 / 7 ≤ s → G s = 0 := fun s h => by
    simp only [G]
    rw [smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), sub_self,
      mul_zero]
  have hG1 : ∀ s, s ≤ -(1 / 7) → G s = d * log 64 := fun s h => by
    simp only [G]
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero, mul_one]
  have hGc : ∀ i s, G s = c i ↔ w * (2 * t i - 1) = s := fun i s => by
    have e1 : G s = c i ↔ smoothTransition ((s + w) / (2 * w)) = 1 - c i / (d * log 64) := by
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hL.ne', mul_comm, eq_comm]
    rw [e1, hs, div_eq_iff (by linarith)]
    constructor <;> intro h <;> linarith
  refine ⟨G, fun i => w * (2 * t i - 1), ⟨⟨?_, fun s h => ?_⟩, fun s => ⟨?_, ?_⟩,
    fun i j hij => mul_lt_mul_of_pos_left (by linarith [hlt hij]) hw⟩, fun i => ?_,
    hG1 _ (by norm_num), hG0 _ (by norm_num)⟩
  · exact contDiff_const.mul (contDiff_const.sub (smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const _)))
  · rcases le_abs.1 h with h | h
    · rw [hG0 s h, zero_div, Circle.exp_zero]
    · rw [hG1 s (by linarith), mul_div_assoc, log_div_logRate]
      exact Circle.exp_eq_one.2 ⟨d, by push_cast; rfl⟩
  · rintro ⟨m, hm⟩
    rw [exp_mul_eight_iff] at hm
    have h1 : 0 ≤ G s := mul_nonneg hL.le (sub_nonneg.2 (smoothTransition.le_one _))
    have h2 : G s ≤ d * log 64 :=
      mul_le_of_le_one_right hL.le (sub_le_self _ (smoothTransition.nonneg _))
    have h3 : (0 : ℝ) < m := by
      by_contra h0
      nlinarith
    have h4 : (m : ℝ) < d + 1 := by
      by_contra h0
      nlinarith
    have h5 : 0 < m := by exact_mod_cast h3
    have h6 : m < d + 1 := by exact_mod_cast h4
    lift m to ℕ using h5.le
    refine ⟨⟨d - m, by omega⟩, (hGc _ s).1 (hm.trans ?_)⟩
    simp only [c]
    push_cast [Nat.cast_sub (show m ≤ d by omega)]
    ring
  · rintro ⟨i, rfl⟩
    refine ⟨d - (i : ℕ), exp_mul_eight_iff.2 (((hGc i _).2 rfl).trans ?_)⟩
    simp only [c]
    push_cast
    ring
  · have e1 : (w * (2 * t i - 1) + w) / (2 * w) = t i := by
      field_simp
      ring
    rw [(hG _).deriv, e1]
    have e2 : d * log 64 * -(deriv smoothTransition (t i) * (1 / (2 * w))) =
        -(d * (log 64 * deriv smoothTransition (t i) / (2 * w))) := by
      field_simp
    have e3 : 3 ≤ log 64 * deriv smoothTransition (t i) / (2 * w) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [hwd i]
    rw [e2, neg_le_neg_iff]
    nlinarith

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
