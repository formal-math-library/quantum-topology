/-
The page of a half-twisted book in the twist box.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Slit
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The sheets of the page in a twist box

In a twist box the page on which the new function is `r ≥ 0` is the double cover `ζ ^ 2 = D (t, r)`
of the half plane of the points `(t, r)`.  After one half twist `D` has one zero, at depth one.  The
half plane opened along the slit from the edge to this zero has a continuous square root of `D`.

## Main results

* `HalfTwist.IsTwist.exists_sheets`: the function `D`.
-/

open Set Function Filter Topology
open scoped ContDiff NNReal

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {m : ℕ} {ε θ : ℝ} {χ a : ℝ → ℝ}

namespace IsTwist

variable (h : IsTwist m ε χ a)

include h

theorem cutoff_mem (r : ℝ) : χ r ∈ Icc (0 : ℝ) 1 := by
  rcases le_total r 5 with hr | hr
  · rw [h.cutoff_eq_one r hr]
    exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨?_, (h.antitone_cutoff hr).trans_eq (h.cutoff_eq_one 5 le_rfl)⟩
    rw [← h.cutoff_eq_zero (max r 14) (le_max_right _ _)]
    exact h.antitone_cutoff (le_max_left _ _)

/-- The cut-off is a contraction with a constant less than one half. -/
theorem exists_lipschitzWith : ∃ K : ℝ≥0, K < 1 / 2 ∧ LipschitzWith K χ := by
  have hd : Continuous (deriv χ) := h.contDiff_cutoff.continuous_deriv (by simp)
  have hle : ∀ r, deriv χ r ≤ 0 := fun r => h.antitone_cutoff.deriv_nonpos
  obtain ⟨r₀, -, hr₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (3 : ℝ) ≤ 14))
    hd.continuousOn
  have h0 := h.neg_half_lt_deriv r₀
  have hc : ((-deriv χ r₀).toNNReal : ℝ) = -deriv χ r₀ :=
    Real.coe_toNNReal _ (by linarith [hle r₀])
  refine ⟨(-deriv χ r₀).toNNReal, ?_, lipschitzWith_of_nnnorm_deriv_le
    (h.contDiff_cutoff.differentiable (by simp)) fun r => ?_⟩
  · rw [← NNReal.coe_lt_coe, hc]
    push_cast
    linarith
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonpos (hle r), hc, neg_le_neg_iff]
  by_cases hr : r ∈ Icc (3 : ℝ) 14
  · exact hr₀ hr
  · refine (hle r₀).trans_eq (Eq.symm ?_)
    rcases lt_or_ge r 3 with h3 | h3
    · refine (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const r 1)
      filter_upwards [Iio_mem_nhds h3] with x hx
      exact h.cutoff_eq_one x ((show x < 3 from hx).le.trans (by norm_num))
    · have h14 : 14 < r := by
        by_contra! h14
        exact hr ⟨h3, h14⟩
      refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const r 0)
      filter_upwards [Ioi_mem_nhds h14] with x hx
      exact h.cutoff_eq_zero x hx.le

/-- The deformation of the plane at each time has a continuous inverse. -/
theorem exists_inverse : ∃ N : ℝ × ℂ → ℂ, Continuous N ∧ ∀ t q z,
    z + χ ‖z‖ * (1 - Complex.exp (a t * Complex.I)) = q ↔ z = N (t, q) := by
  obtain ⟨K, hK, hχ⟩ := h.exists_lipschitzWith
  let w : ℝ → ℂ := fun t => 1 - Complex.exp (a t * Complex.I)
  have hw : Continuous w := by
    have := h.contDiff_angle.continuous
    fun_prop
  have hw2 : ∀ t, ‖w t‖ ≤ 2 := fun t => by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  let f : ℝ × ℂ → ℂ → ℂ := fun p z => p.2 - χ ‖z‖ * w p.1
  have hf : ∀ p, ContractingWith (2 * K) (f p) := fun p => by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    · rw [← NNReal.coe_lt_coe] at hK ⊢
      push_cast at hK ⊢
      linarith
    have h1 := hχ.dist_le_mul ‖z‖ ‖z'‖
    have h2 := (dist_norm_norm_le z z').trans_eq (dist_eq_norm z z').symm
    rw [dist_eq_norm, show f p z - f p z' = ((χ ‖z'‖ - χ ‖z‖ : ℝ) : ℂ) * w p.1 by
      simp only [f]; push_cast; ring, norm_mul, Complex.norm_real, ← dist_eq_norm, dist_comm]
    push_cast
    calc _ ≤ (K * dist z z') * 2 := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 K.2))
          (hw2 _) (norm_nonneg _) (mul_nonneg K.2 dist_nonneg)
      _ = _ := by ring
  refine ⟨fun p => (hf p).fixedPoint (f p), ?_, fun t q z => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p₀ => tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun p =>
      (hf p).fixedPoint_lipschitz_in_map (hf p₀) (C := ‖p.2 - p₀.2‖ + ‖w p.1 - w p₀.1‖)
        fun z => ?_) (Continuous.tendsto' (by fun_prop) p₀ 0 (by simp))
    have h1 := h.cutoff_mem ‖z‖
    rw [dist_eq_norm, show f p z - f p₀ z = (p.2 - p₀.2) - χ ‖z‖ * (w p.1 - w p₀.1) by
      simp only [f]; ring]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h1.2
  · have h1 : z + χ ‖z‖ * w t = q ↔ IsFixedPt (f (t, q)) z := by
      rw [IsFixedPt, sub_eq_iff_eq_add, eq_comm]
    exact h1.trans ⟨(hf _).fixedPoint_unique, fun hz => hz ▸ (hf _).fixedPoint_isFixedPt⟩

/-- Before and after the half twists there is no turn. -/
private theorem exp_angle {t : ℝ} (ht : ε / 2 ≤ |t|) : Complex.exp (a t * Complex.I) = 1 := by
  rcases le_abs'.1 ht with ht | ht
  · simp [h.angle_eq_zero _ ht]
  · rw [h.angle_eq _ ht, Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; ring⟩

/-- **The sheets of the pages.**  In the box the new function is `r exp (i θ)` on a double cover of
the points `(t, r)`. -/
theorem exists_sheets (θ : ℝ) : ∃ D : ℝ × ℝ → ℂ, Continuous D ∧
    (∀ t ζ (r : ℝ), twistModel χ a (t, ζ) = r * Complex.exp (θ * Complex.I) ↔ ζ ^ 2 = D (t, r)) ∧
    (∀ t r, ε / 2 ≤ |t| ∨ 14 ≤ |r| → D (t, r) = 1 + r * Complex.exp ((θ - t) * Complex.I)) ∧
    (∀ t r, |r| ≤ 1 →
      D (t, r) = Complex.exp (a t * Complex.I) + r * Complex.exp ((θ - t) * Complex.I)) ∧
    (∀ t r, |r| < 14 → ‖D (t, r)‖ < 15) ∧
    ∀ t r, D (t, r) = 0 →
      (r : ℂ) * Complex.exp ((θ - t) * Complex.I) = -Complex.exp (a t * Complex.I) := by
  obtain ⟨N, hN, hNe⟩ := h.exists_inverse
  have hexp : ∀ t r : ℝ, ‖(r : ℂ) * Complex.exp ((θ - t) * Complex.I)‖ = |r| := fun t r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨fun p => 1 + N (p.1, p.2 * Complex.exp ((θ - p.1) * Complex.I)), by fun_prop,
    fun t ζ r => ?_, fun t r htr => ?_, fun t r hr => ?_, fun t r hr => ?_, fun t r h0 => ?_⟩
  · rw [eq_comm (a := ζ ^ 2), ← eq_sub_iff_add_eq', eq_comm (a := N _), ← hNe, twistModel, sub_mul,
      Complex.exp_sub, ← mul_div_assoc, eq_div_iff (Complex.exp_ne_zero _), mul_comm]
  · rw [add_right_inj, eq_comm, ← hNe]
    rcases htr with ht | hr
    · rw [h.exp_angle ht, sub_self, mul_zero, add_zero]
    · rw [hexp, h.cutoff_eq_zero _ hr, Complex.ofReal_zero, zero_mul, add_zero]
  · have h1 : ‖(r : ℂ) * Complex.exp ((θ - t) * Complex.I) - (1 - Complex.exp (a t * Complex.I))‖ ≤
        3 := by
      refine (norm_sub_le _ _).trans ?_
      have := norm_sub_le 1 (Complex.exp (a t * Complex.I))
      rw [Complex.norm_exp_ofReal_mul_I, norm_one] at this
      rw [hexp]
      linarith
    have h2 := (hNe t (r * Complex.exp ((θ - t) * Complex.I)) _).1
      (by rw [h.cutoff_eq_one _ (h1.trans (by norm_num)), Complex.ofReal_one, one_mul,
        sub_add_cancel])
    show 1 + N _ = _
    rw [← h2]
    ring
  · set z := N (t, r * Complex.exp ((θ - t) * Complex.I)) with hz
    have h1 := (hNe t _ z).2 hz
    show ‖1 + z‖ < 15
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_one]
    by_contra! h2
    rw [h.cutoff_eq_zero _ (by linarith), Complex.ofReal_zero, zero_mul, add_zero] at h1
    rw [h1, hexp] at h2
    linarith
  · have h1 := (hNe t (r * Complex.exp ((θ - t) * Complex.I)) (-1)).2
      (by linear_combination -h0)
    rw [norm_neg, norm_one, h.cutoff_eq_one 1 (by norm_num)] at h1
    rw [← h1]
    push_cast
    ring

end IsTwist

/-- The time of the box at which the zero of the double cover lies on the page of angle `θ`. -/
theorem IsTwist.exists_turnTime (h : IsTwist 1 ε χ a) (hε : 0 < ε) (hθ : |θ| + ε < Real.pi) :
    ∃ t₁ ∈ Ioo (-(ε / 2)) (ε / 2), t₁ + a t₁ = Real.pi + θ ∧ ∀ t ∈ Ioo (-ε) ε,
      Complex.exp ((θ - t) * Complex.I) = -Complex.exp (a t * Complex.I) → t = t₁ := by
  obtain ⟨hθ₀, hθ₁⟩ := abs_lt.1 (lt_sub_iff_add_lt.2 hθ)
  have hmono : StrictMono fun t => t + a t := strictMono_id.add_monotone h.monotone_angle
  have h1 := h.angle_eq_zero (-(ε / 2)) le_rfl
  have h2 := h.angle_eq (ε / 2) le_rfl
  obtain ⟨t₁, ht₁, he⟩ := intermediate_value_Icc (by linarith : -(ε / 2) ≤ ε / 2)
    (continuous_id.add h.contDiff_angle.continuous).continuousOn
    (show Real.pi + θ ∈ _ by
      constructor
      · show -(ε / 2) + a _ ≤ _
        linarith
      · show _ ≤ ε / 2 + a _
        rw [h2]
        push_cast
        linarith)
  have he' : t₁ + a t₁ = Real.pi + θ := he
  refine ⟨t₁, ⟨ht₁.1.lt_of_ne fun h0 => ?_, ht₁.2.lt_of_ne fun h0 => ?_⟩, he', fun t ht hexp => ?_⟩
  · rw [← h0, h1] at he'
    linarith
  · rw [h0, h2] at he'
    push_cast at he'
    linarith
  · refine hmono.injective (Eq.trans ?_ he.symm)
    have h3 : Complex.exp ((θ + Real.pi - t - a t : ℝ) * Complex.I) = 1 := by
      rw [show ((θ + Real.pi - t - a t : ℝ) : ℂ) * Complex.I =
        (θ - t) * Complex.I + Real.pi * Complex.I - a t * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I, hexp]
      field_simp [Complex.exp_ne_zero]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h3
    have h5 : θ + Real.pi - t - a t = k * (2 * Real.pi) := by
      have := mul_right_cancel₀ Complex.I_ne_zero (hk.trans (by ring :
        (k : ℂ) * (2 * Real.pi * Complex.I) = (k * (2 * Real.pi)) * Complex.I))
      exact_mod_cast this
    have h6 : 0 ≤ a t := by
      rcases le_total t (-(ε / 2)) with h' | h'
      · rw [h.angle_eq_zero t h']
      · exact h1.symm.le.trans (h.monotone_angle h')
    have h7 : a t ≤ 2 * Real.pi := by
      have h8 : a (ε / 2) = 2 * Real.pi := by rw [h2]; push_cast; ring
      rcases le_total t (ε / 2) with h' | h'
      · exact (h.monotone_angle h').trans h8.le
      · rw [h.angle_eq t h']
        push_cast
        linarith
    have h8 : k = 0 := by
      have h9 : (-1 : ℝ) < k := by
        by_contra! hk1
        linarith [mul_le_mul_of_nonneg_right hk1 Real.two_pi_pos.le, ht.2]
      have h10 : (k : ℝ) < 1 := by
        by_contra! hk1
        linarith [mul_le_mul_of_nonneg_right hk1 Real.two_pi_pos.le, ht.1]
      have h11 : (-1 : ℤ) < k := by exact_mod_cast h9
      have h12 : k < (1 : ℤ) := by exact_mod_cast h10
      omega
    rw [h8] at h5
    push_cast at h5
    show t + a t = _
    linarith

/-- The opened half plane, with the slit at the time `t₁`. -/
def openPoint (ε t₁ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (t₁ + ε / 8 * (slit ((p.1 - t₁) / (ε / 8), p.2)).1, (slit ((p.1 - t₁) / (ε / 8), p.2)).2)

section OpenPoint

variable {t₁ : ℝ}

theorem continuous_openPoint (ε t₁ : ℝ) : Continuous (openPoint ε t₁) := by
  have h : Continuous fun p : ℝ × ℝ => slit ((p.1 - t₁) / (ε / 8), p.2) :=
    continuous_slit.comp (by fun_prop)
  exact (continuous_const.add (continuous_const.mul h.fst)).prodMk h.snd

/-- Far from the slit nothing moves. -/
theorem openPoint_eq_self (hε : 0 < ε) {p : ℝ × ℝ} (hp : 0 ≤ p.2)
    (h : 3 ≤ p.2 ∨ 3 * (ε / 8) ≤ |p.1 - t₁|) : openPoint ε t₁ p = p := by
  have h8 : 0 < ε / 8 := by positivity
  rw [openPoint, slit_eq_self (p := ((p.1 - t₁) / (ε / 8), p.2)) hp (h.imp id fun h => by
    rwa [abs_div, abs_of_pos h8, le_div_iff₀ h8])]
  refine Prod.ext ?_ rfl
  show t₁ + ε / 8 * ((p.1 - t₁) / (ε / 8)) = p.1
  rw [mul_div_cancel₀ _ h8.ne']
  ring

/-- Only opposite points of the segment are identified. -/
theorem eq_or_of_openPoint_eq (hε : 0 < ε) {p p' : ℝ × ℝ} (hp : 0 ≤ p.2) (hp' : 0 ≤ p'.2)
    (h : openPoint ε t₁ p = openPoint ε t₁ p') :
    p = p' ∨ p.2 = 0 ∧ p'.2 = 0 ∧ p'.1 - t₁ = -(p.1 - t₁) ∧ |p.1 - t₁| ≤ ε / 8 := by
  have h8 : 0 < ε / 8 := by positivity
  have h1 : slit ((p.1 - t₁) / (ε / 8), p.2) = slit ((p'.1 - t₁) / (ε / 8), p'.2) :=
    Prod.ext (mul_left_cancel₀ h8.ne' (add_left_cancel (congrArg Prod.fst h)))
      (show (openPoint ε t₁ p).2 = (openPoint ε t₁ p').2 by rw [h])
  refine (eq_or_of_slit_eq (p := ((p.1 - t₁) / (ε / 8), p.2))
    (p' := ((p'.1 - t₁) / (ε / 8), p'.2)) hp hp' h1).imp (fun h2 => ?_) fun h2 => ?_
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    exact Prod.ext (sub_left_inj.1 ((div_left_inj' h8.ne').1 h3)) h4
  · obtain ⟨h3, h4, h5, h6⟩ := h2
    refine ⟨h3, h4, ?_, ?_⟩
    · rwa [← neg_div, div_left_inj' h8.ne'] at h5
    · rwa [abs_div, abs_of_pos h8, div_le_one h8] at h6

/-- Every point of the half plane is reached. -/
theorem exists_openPoint_eq (hε : 0 < ε) {p' : ℝ × ℝ} (hp' : 0 ≤ p'.2) :
    ∃ p : ℝ × ℝ, 0 ≤ p.2 ∧ openPoint ε t₁ p = p' := by
  have h8 : 0 < ε / 8 := by positivity
  obtain ⟨p, hp, h⟩ := exists_slit_eq (p' := ((p'.1 - t₁) / (ε / 8), p'.2)) hp'
  refine ⟨(t₁ + ε / 8 * p.1, p.2), hp, ?_⟩
  rw [openPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ h8.ne', h]
  refine Prod.ext ?_ rfl
  show t₁ + ε / 8 * ((p'.1 - t₁) / (ε / 8)) = p'.1
  rw [mul_div_cancel₀ _ h8.ne']
  ring

/-- Points come near the slit only from near the segment. -/
theorem eq_of_openPoint (hε : 0 < ε) {p : ℝ × ℝ} (hp : 0 ≤ p.2)
    (h : 3 ≤ (openPoint ε t₁ p).2 ∨ 3 * (ε / 8) ≤ |(openPoint ε t₁ p).1 - t₁|) :
    openPoint ε t₁ p = p := by
  have h0 : 0 ≤ (openPoint ε t₁ p).2 := snd_slit_nonneg _
  have h1 := openPoint_eq_self (t₁ := t₁) hε h0 h
  rcases eq_or_of_openPoint_eq hε h0 hp h1 with h2 | ⟨h2, -, h3, h4⟩
  · exact h2
  · exfalso
    rcases h with h | h <;> linarith

/-- The image is on the edge exactly for the points of the edge off the segment. -/
theorem snd_openPoint_eq_zero_iff (hε : 0 < ε) {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    (openPoint ε t₁ p).2 = 0 ↔ p.2 = 0 ∧ ε / 8 ≤ |p.1 - t₁| := by
  have h8 : 0 < ε / 8 := by positivity
  refine (snd_slit_eq_zero_iff (p := ((p.1 - t₁) / (ε / 8), p.2)) hp).trans
    (and_congr_right fun _ => ?_)
  rw [abs_div, abs_of_pos h8, one_le_div h8]

/-- The segment of the edge is folded onto the slit. -/
theorem openPoint_of_abs_le (hε : 0 < ε) {t : ℝ} (ht : |t - t₁| ≤ ε / 8) :
    openPoint ε t₁ (t, 0) = (t₁, 1 - |t - t₁| / (ε / 8)) := by
  have h8 : 0 < ε / 8 := by positivity
  rw [openPoint, slit_of_abs_le_one (by rwa [abs_div, abs_of_pos h8, div_le_one h8]), mul_zero,
    add_zero, abs_div, abs_of_pos h8]

/-- The times of the box are kept. -/
theorem abs_fst_openPoint_lt (hε : 0 < ε) (ht₁ : |t₁| < ε / 2) {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    |(openPoint ε t₁ p).1| < ε ↔ |p.1| < ε := by
  rcases le_or_gt (3 * (ε / 8)) |p.1 - t₁| with h | h
  · rw [openPoint_eq_self hε hp (Or.inr h)]
  · have h1 : |(openPoint ε t₁ p).1 - t₁| < 3 * (ε / 8) := by
      by_contra! h1
      rw [eq_of_openPoint hε hp (Or.inr h1)] at h1
      linarith
    have h2 : ∀ t, |t - t₁| < 3 * (ε / 8) → |t| < ε := fun t h => by
      have := abs_add_le (t - t₁) t₁
      rw [sub_add_cancel] at this
      linarith
    exact iff_of_true (h2 _ h1) (h2 _ h)

end OpenPoint

end FurtherProofs.ContactClass.HalfTwist
