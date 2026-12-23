/-
The part of the hyperelliptic model off its spine, parametrised by a half plane.
-/
import Canon.Lemmas.Knot.RectSurface.Model.Loop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The collar of the model

Off the spine the curve `w ^ 2 = poly g a x` is the image of the right half plane under
`collar g a z = (cosh z, collarW g a z)`, with period `4 π i`.  The curves
`level g a u θ = collar g a (u + 2 i θ)`, `u > 0`, lie over the ellipses with foci `-1, 1`, and
tend to the spine as `u` tends to `0`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex Filter
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ}

/-- The square root of `poly g a (cosh z)` over the right half plane. -/
def collarW (g : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (2 ^ (2 * g + 1)) : ℝ) : ℂ)⁻¹ * exp ((2 * g + 1) * z / 2) *
    ∏ j ∈ Finset.range (2 * g + 1),
      sqrtC (1 - exp (-(z - Real.arccos (a j) * I))) *
        sqrtC (1 - exp (-(z + Real.arccos (a j) * I)))

/-- The parametrisation of the curve off its spine. -/
def collar (g : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ × ℂ := (cosh z, collarW g a z)

/-- The closed curve at distance `u` from the spine. -/
def level (g : ℕ) (a : ℕ → ℝ) (u θ : ℝ) : ℂ × ℂ := collar g a (u + 2 * θ * I)

theorem re_one_sub_exp_pos {z : ℂ} (hz : 0 < z.re) (b : ℝ) :
    0 < (1 - exp (-(z - b * I))).re ∧ 0 < (1 - exp (-(z + b * I))).re := by
  have h : ∀ y : ℂ, 0 < y.re → 0 < (1 - exp (-y)).re := fun y hy => by
    have h1 : (exp (-y)).re ≤ ‖exp (-y)‖ := Complex.re_le_norm _
    have h2 : ‖exp (-y)‖ < 1 := by rw [norm_exp, neg_re, Real.exp_lt_one_iff]; linarith
    rw [sub_re, one_re]
    linarith
  exact ⟨h _ (by simpa using hz), h _ (by simpa using hz)⟩

theorem cosh_sub_cos (z : ℂ) (b : ℝ) :
    cosh z - (Real.cos b : ℂ) =
      exp z / 2 * ((1 - exp (-(z - b * I))) * (1 - exp (-(z + b * I)))) := by
  have e1 : exp (-(z - b * I)) = exp (-z) * exp (b * I) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (-(z + b * I)) = exp (-z) * exp (-(b * I)) := by rw [← exp_add]; congr 1; ring
  have e3 : exp z * exp (-z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e4 : exp (b * I) * exp (-(b * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e5 : (Real.cos b : ℂ) = (exp (b * I) + exp (-(b * I))) / 2 := by
    rw [ofReal_cos, cos, neg_mul]
  rw [e1, e2, e5, cosh]
  linear_combination (-(exp z * exp (-z) ^ 2) / 2) * e4 +
    ((exp (b * I) + exp (-(b * I)) - exp (-z)) / 2) * e3

theorem collarW_mul_self (hr : IsRoots g a) {z : ℂ} (hz : 0 < z.re) :
    collarW g a z * collarW g a z = poly g a (cosh z) := by
  have hf : ∀ j ∈ Finset.range (2 * g + 1), cosh z - a j = exp z / 2 *
      ((1 - exp (-(z - Real.arccos (a j) * I))) * (1 - exp (-(z + Real.arccos (a j) * I)))) := by
    intro j hj
    have h := hr.mem_Icc (by simpa [Nat.lt_succ_iff] using hj)
    rw [← cosh_sub_cos, Real.cos_arccos h.1 h.2]
  rw [poly, Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, div_pow, ← exp_nat_mul, collarW, mul_mul_mul_comm, mul_mul_mul_comm
      (((Real.sqrt (2 ^ (2 * g + 1)) : ℝ) : ℂ)⁻¹), ← mul_inv, ← ofReal_mul,
    Real.mul_self_sqrt (by positivity), ← exp_add, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
  · push_cast
    rw [inv_mul_eq_div]
    congr 2
    ring
  · obtain ⟨h1, h2⟩ := re_one_sub_exp_pos hz (Real.arccos (a j))
    rw [mul_mul_mul_comm, sqrtC_mul_self (slitPlane_ne_zero (mem_slitPlane_of_re_pos h1)),
      sqrtC_mul_self (slitPlane_ne_zero (mem_slitPlane_of_re_pos h2))]

theorem collar_mem_curve (hr : IsRoots g a) {z : ℂ} (hz : 0 < z.re) :
    collar g a z ∈ curve g a :=
  mem_curve.2 (collarW_mul_self hr hz)

theorem collarW_add_two_pi_I (g : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    collarW g a (z + 2 * π * I) = -collarW g a z := by
  have h1 : ∀ b : ℂ, exp (-((z + 2 * π * I) - b)) = exp (-(z - b)) := fun b => by
    rw [show -((z + 2 * π * I) - b) = -(z - b) + (-1 : ℤ) * (2 * π * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : ∀ b : ℂ, exp (-((z + 2 * π * I) + b)) = exp (-(z + b)) := fun b => by
    simpa [sub_neg_eq_add] using h1 (-b)
  have h3 : exp ((2 * g + 1) * (z + 2 * π * I) / 2) = -exp ((2 * g + 1) * z / 2) := by
    rw [show (2 * (g : ℂ) + 1) * (z + 2 * π * I) / 2 =
        (2 * g + 1) * z / 2 + (g * (2 * π * I) + π * I) by ring, exp_add, exp_add,
      exp_nat_mul_two_pi_mul_I, exp_pi_mul_I]
    ring
  simp only [collarW, h1, h2, h3]
  ring

theorem collar_add_two_pi_I (g : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    collar g a (z + 2 * π * I) = (cosh z, -collarW g a z) := by
  refine Prod.ext ?_ (collarW_add_two_pi_I g a z)
  simp only [collar, cosh]
  rw [show -(z + 2 * π * I) = -z + (-1 : ℤ) * (2 * π * I) by push_cast; ring, exp_add,
    exp_add, exp_two_pi_mul_I, exp_int_mul_two_pi_mul_I, mul_one, mul_one]

theorem collar_add_four_pi_I (g : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    collar g a (z + 4 * π * I) = collar g a z := by
  rw [show z + 4 * π * I = z + 2 * π * I + 2 * π * I by ring, collar_add_two_pi_I]
  refine Prod.ext ?_ (by rw [collarW_add_two_pi_I, neg_neg]; rfl)
  exact ((congrArg Prod.fst (collar_add_two_pi_I g a z)) :)

theorem collarW_ne_zero {z : ℂ} : collarW g a z ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (ofReal_ne_zero.2 ?_)) (exp_ne_zero _))
    (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (sqrtC_ne_zero _) (sqrtC_ne_zero _))
  positivity

theorem exp_eq_exp_of_cosh_eq {z z' : ℂ} (hz : 0 < z.re) (hz' : 0 < z'.re)
    (h : cosh z = cosh z') : exp z = exp z' := by
  have h1 : (exp z - exp z') * (exp z * exp z' - 1) = 0 := by
    simp only [cosh, exp_neg] at h
    field_simp at h
    linear_combination h
  refine (mul_eq_zero.1 h1).elim sub_eq_zero.1 fun h2 => absurd (sub_eq_zero.1 h2) fun h3 => ?_
  have := congrArg (‖·‖) h3
  simp only [norm_mul, norm_exp, norm_one, ← Real.exp_add, Real.exp_eq_one_iff] at this
  linarith

theorem collar_eq_collar {z z' : ℂ} (hz : 0 < z.re) (hz' : 0 < z'.re)
    (h : collar g a z = collar g a z') : ∃ m : ℤ, z = z' + m * (4 * π * I) := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1
    (exp_eq_exp_of_cosh_eq hz hz' (congrArg Prod.fst h))
  have hper : Function.Periodic (collar g a) (4 * π * I) := collar_add_four_pi_I g a
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact ⟨k, by rw [hm]; push_cast; ring⟩
  · exfalso
    have h2 : collar g a z = collar g a (z' + 2 * π * I) := by
      rw [hm, show z' + ((2 * k + 1 : ℤ) : ℂ) * (2 * π * I) =
        z' + 2 * π * I + k * (4 * π * I) by push_cast; ring]
      exact hper.int_mul k _
    rw [h, collar_add_two_pi_I] at h2
    have h3 : collarW g a z' = -collarW g a z' := congrArg Prod.snd h2
    exact collarW_ne_zero (g := g) (a := a) (z := z') (by linear_combination h3 / 2)

theorem exists_collar_eq (hr : IsRoots g a) {q : ℂ × ℂ} (hq : q ∈ curve g a)
    (hs : q ∉ spine g a) : ∃ z : ℂ, 0 < z.re ∧ collar g a z = q := by
  obtain ⟨η, hη, hn⟩ : ∃ η : ℂ, (η + η⁻¹) / 2 = q.1 ∧ 1 < ‖η‖ := by
    obtain ⟨s, hs2⟩ : ∃ s : ℂ, q.1 ^ 2 - 1 = s * s := by
      rcases eq_or_ne (q.1 ^ 2 - 1) 0 with h | h
      exacts [⟨0, by rw [h, mul_zero]⟩, ⟨_, (sqrtC_mul_self h).symm⟩]
    have hmul : (q.1 + s) * (q.1 - s) = 1 := by linear_combination hs2
    have h1 : (q.1 + s)⁻¹ = q.1 - s := inv_eq_of_mul_eq_one_right hmul
    have h2 : (q.1 - s)⁻¹ = q.1 + s := inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hmul)
    rcases lt_trichotomy ‖q.1 + s‖ 1 with h | h | h
    · refine ⟨q.1 - s, by rw [h2]; ring, ?_⟩
      have h3 := congrArg (‖·‖) hmul
      simp only [norm_mul, norm_one] at h3
      have h4 : 0 ≤ ‖q.1 + s‖ := norm_nonneg _
      have h5 : 0 ≤ ‖q.1 - s‖ := norm_nonneg _
      nlinarith
    · exfalso
      have hx : q.1 = (((q.1 + s).re : ℝ) : ℂ) := by
        have h3 : conj (q.1 + s) = q.1 - s := by
          rw [← h1, Complex.inv_def, normSq_eq_norm_sq, h]
          simp
        have h4 := Complex.add_conj (q.1 + s)
        rw [h3] at h4
        push_cast at h4
        linear_combination (1 / 2 : ℂ) * h4
      refine hs ⟨hq, by rw [hx, ofReal_im], ?_⟩
      have h5 := Complex.abs_re_le_norm (q.1 + s)
      rw [hx, ofReal_re]
      rw [h] at h5
      exact abs_le.1 h5
    · exact ⟨q.1 + s, by rw [h1]; ring, h⟩
  have h0 : η ≠ 0 := fun h => by simp [h] at hn; linarith
  have hz : 0 < (log η).re := by rw [log_re]; exact Real.log_pos hn
  have hx : cosh (log η) = q.1 := by rw [cosh, exp_neg, exp_log h0, hη]
  have hw : q.2 * q.2 = collarW g a (log η) * collarW g a (log η) := by
    rw [mem_curve.1 hq, collarW_mul_self hr hz, hx]
  rcases mul_self_eq_mul_self_iff.1 hw with h | h
  · exact ⟨log η, hz, Prod.ext hx h.symm⟩
  · exact ⟨log η + 2 * π * I, by simpa using hz,
      by rw [collar_add_two_pi_I]; exact Prod.ext hx h.symm⟩

theorem contDiffAt_collar {z : ℂ} (hz : 0 < z.re) : ContDiffAt ℂ ω (collar g a) z := by
  refine (Complex.contDiff_cosh (n := ω)).contDiffAt.prodMk ?_
  refine (contDiffAt_const.mul (by fun_prop)).mul (contDiffAt_prod fun j _ => ?_)
  obtain ⟨h1, h2⟩ := re_one_sub_exp_pos hz (Real.arccos (a j))
  refine (ContDiffAt.comp (g := sqrtC) z (contDiffAt_sqrtC (mem_slitPlane_of_re_pos h1))
    (by fun_prop)).mul ?_
  exact ContDiffAt.comp (g := sqrtC) z (contDiffAt_sqrtC (mem_slitPlane_of_re_pos h2))
    (by fun_prop)

theorem conj_sqrtC {z : ℂ} (hz : 0 < z.re) : sqrtC (conj z) = conj (sqrtC z) := by
  rw [sqrtC, sqrtC, log_conj z (slitPlane_arg_ne_pi (mem_slitPlane_of_re_pos hz)), ← exp_conj,
    map_div₀, map_ofNat]

theorem collar_conj {z : ℂ} (hz : 0 < z.re) :
    collar g a (conj z) = (conj (collar g a z).1, conj (collar g a z).2) := by
  refine Prod.ext (cosh_conj z) ?_
  simp only [collar, collarW, map_mul, map_prod, map_inv₀, conj_ofReal, ← exp_conj]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) (Finset.prod_congr rfl fun j _ => ?_)
  · simp [map_ofNat]
  · obtain ⟨h1, h2⟩ := re_one_sub_exp_pos hz (Real.arccos (a j))
    rw [← conj_sqrtC h1, ← conj_sqrtC h2, mul_comm (sqrtC (conj (1 - exp _)))]
    simp only [map_sub, map_one, ← exp_conj, map_neg, map_add, map_mul, conj_ofReal, conj_I,
      mul_neg, sub_neg_eq_add]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]

/-! ### The level curves -/

theorem re_level_arg (u θ : ℝ) : ((u : ℂ) + 2 * θ * I).re = u := by simp

theorem level_mem_curve (hr : IsRoots g a) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    level g a u θ ∈ curve g a :=
  collar_mem_curve hr (by rwa [re_level_arg])

theorem periodic_level (g : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    Function.Periodic (level g a u) (2 * π) := by
  intro θ
  unfold level
  push_cast
  rw [show (u : ℂ) + 2 * (θ + 2 * π) * I = u + 2 * θ * I + 4 * π * I by ring,
    collar_add_four_pi_I]

theorem level_eq_level {u : ℝ} (hu : 0 < u) {s θ : ℝ}
    (h : level g a u s = level g a u θ) : ∃ k : ℤ, s - θ = k * (2 * π) := by
  obtain ⟨m, hm⟩ := collar_eq_collar (by rwa [re_level_arg]) (by rwa [re_level_arg]) h
  refine ⟨m, ?_⟩
  have := congrArg Complex.im hm
  simp at this
  linarith

theorem contDiffAt_uncurry_level {u θ : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ ∞ (Function.uncurry (level g a)) (u, θ) := by
  have h : ContDiffAt ℝ ∞ (collar g a) ((u : ℂ) + 2 * θ * I) :=
    ((contDiffAt_collar (by rwa [re_level_arg])).restrict_scalars ℝ).of_le (by simp)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) + 2 * p.2 * I :=
    (ofRealCLM.contDiff.comp contDiff_fst).add
      ((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const)
  exact ContDiffAt.comp (g := collar g a) (u, θ) h h2.contDiffAt

theorem contDiff_level {u : ℝ} (hu : 0 < u) : ContDiff ℝ ∞ (level g a u) :=
  contDiff_iff_contDiffAt.2 fun θ =>
    (contDiffAt_uncurry_level hu).comp θ (contDiffAt_const.prodMk contDiffAt_id)

theorem hasDerivAt_fst_level (g : ℕ) (a : ℕ → ℝ) (u θ : ℝ) :
    HasDerivAt (fun t => (level g a u t).1) (sinh (u + 2 * θ * I) * (2 * I)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (u : ℂ) + 2 * t * I) (2 * I) θ := by
    have := (((ofRealCLM.hasDerivAt (x := θ)).const_mul (2 : ℂ)).mul_const I).const_add (u : ℂ)
    simpa using this
  exact (Complex.hasDerivAt_cosh ((u : ℂ) + 2 * θ * I)).comp θ h1

theorem sinh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : sinh z ≠ 0 := by
  intro h
  have h1 : exp (-z) = exp z := by
    rw [sinh, div_eq_zero_iff, sub_eq_zero] at h
    exact (h.resolve_right two_ne_zero).symm
  have := congrArg (‖·‖) h1
  simp only [norm_exp, neg_re, Real.exp_eq_exp] at this
  linarith

theorem deriv_level_ne_zero {u : ℝ} (hu : 0 < u) (θ : ℝ) : deriv (level g a u) θ ≠ 0 := by
  intro h
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt θ
    (((contDiff_level (g := g) (a := a) hu).differentiable (by simp)) θ).hasDerivAt
  have h2 := h1.unique (hasDerivAt_fst_level g a u θ)
  rw [h, map_zero, eq_comm, mul_eq_zero] at h2
  exact h2.elim (sinh_ne_zero_of_re_pos (by rwa [re_level_arg]))
    (mul_ne_zero two_ne_zero I_ne_zero)

/-- The sum of the distances to the foci. -/
theorem norm_cosh_add_norm_cosh (z : ℂ) :
    ‖cosh z - 1‖ + ‖cosh z + 1‖ = 2 * Real.cosh z.re := by
  have h1 : cosh z - 1 = 2 * (sinh (z / 2) * sinh (z / 2)) := by
    have := cosh_two_mul (z / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at this
    linear_combination this + Complex.cosh_sq_sub_sinh_sq (z / 2)
  have h2 : cosh z + 1 = 2 * (cosh (z / 2) * cosh (z / 2)) := by
    have := cosh_two_mul (z / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at this
    linear_combination this - Complex.cosh_sq_sub_sinh_sq (z / 2)
  have h4 : ∀ w : ℂ, ‖sinh w‖ ^ 2 + ‖cosh w‖ ^ 2 = Real.cosh (2 * w.re) := by
    intro w
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    rw [← re_add_im w, sinh_add, cosh_add, sinh_mul_I, cosh_mul_I]
    simp only [mul_re, mul_im, add_re, add_im, I_re, I_im, sinh_ofReal_re, sinh_ofReal_im,
      cosh_ofReal_re, cosh_ofReal_im, cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im,
      ofReal_re, ofReal_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
    rw [Real.cosh_two_mul]
    linear_combination (Real.cosh w.re ^ 2 + Real.sinh w.re ^ 2) *
      Real.cos_sq_add_sin_sq w.im
  rw [h1, h2]
  simp only [norm_mul, Complex.norm_two, ← mul_add, ← sq, norm_pow]
  rw [h4]
  congr 2
  simp
  ring

/-- The part of the curve over an ellipse is compact. -/
theorem isCompact_curve_inter (g : ℕ) (a : ℕ → ℝ) (c : ℝ) :
    IsCompact {q ∈ curve g a | ‖q.1 - 1‖ + ‖q.1 + 1‖ ≤ c} := by
  have hcl : IsClosed {q ∈ curve g a | ‖q.1 - 1‖ + ‖q.1 + 1‖ ≤ c} :=
    (isClosed_eq (contDiff_equation g a).continuous continuous_const).inter
      (isClosed_le ((Continuous.norm (continuous_fst.sub continuous_const)).add
        (Continuous.norm (continuous_fst.add continuous_const))) continuous_const)
  have hc : Continuous (poly g a) := by
    unfold poly
    fun_prop
  have hP : IsCompact (poly g a '' Metric.closedBall (0 : ℂ) |c|) :=
    (isCompact_closedBall _ _).image hc
  obtain ⟨B, hB⟩ := hP.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max |c| (B + 1), fun q hq => ?_⟩
  have hx : ‖q.1‖ ≤ |c| := by
    have h : ‖(2 : ℂ) * q.1‖ ≤ c := by
      rw [show (2 : ℂ) * q.1 = (q.1 - 1) + (q.1 + 1) by ring]
      exact (norm_add_le _ _).trans hq.2
    rw [norm_mul, Complex.norm_two] at h
    linarith [le_abs_self c, norm_nonneg q.1]
  have hw := hB _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx))
  rw [← mem_curve.1 hq.1, norm_mul] at hw
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max hx (by nlinarith [norm_nonneg q.2])

/-- The level curves tend to the spine. -/
theorem exists_level_mem (hr : IsRoots g a) {U : Set (ℂ × ℂ)} (hU : U ∈ 𝓝ˢ (spine g a)) :
    ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀, ∀ θ, level g a u θ ∈ U := by
  obtain ⟨V, hVo, hsV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  set c := 2 * Real.cosh 1
  set D := {q ∈ curve g a | ‖q.1 - 1‖ + ‖q.1 + 1‖ ≤ c} \ V
  have hD : IsCompact D := (isCompact_curve_inter g a c).diff hVo
  have hlt : ∀ q ∈ D, 2 < ‖q.1 - 1‖ + ‖q.1 + 1‖ := by
    rintro q ⟨⟨hq, -⟩, hqV⟩
    obtain ⟨z, hz, rfl⟩ := exists_collar_eq hr hq fun h => hqV (hsV h)
    show 2 < ‖cosh z - 1‖ + ‖cosh z + 1‖
    rw [norm_cosh_add_norm_cosh]
    linarith [Real.one_lt_cosh.2 hz.ne']
  obtain ⟨m, hm, hmD⟩ : ∃ m > (2 : ℝ), ∀ q ∈ D, m ≤ ‖q.1 - 1‖ + ‖q.1 + 1‖ := by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨3, by norm_num, by simp [h]⟩
    · obtain ⟨q, hq, hmin⟩ := hD.exists_isMinOn h
        (f := fun q : ℂ × ℂ => ‖q.1 - 1‖ + ‖q.1 + 1‖) (by fun_prop)
      exact ⟨_, hlt q hq, fun q' hq' => hmin hq'⟩
  obtain ⟨δ, hδ, hδm⟩ := Metric.eventually_nhds_iff.1 <|
    ((Real.continuous_cosh.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
      (show Real.cosh 0 < m / 2 by rw [Real.cosh_zero]; linarith))
  refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), fun u hu θ => hVU ?_⟩
  by_contra hV
  have hu1 : u ≤ 1 := hu.2.trans (min_le_left _ _)
  have h1 : ‖(level g a u θ).1 - 1‖ + ‖(level g a u θ).1 + 1‖ = 2 * Real.cosh u := by
    show ‖cosh _ - 1‖ + ‖cosh _ + 1‖ = _
    rw [norm_cosh_add_norm_cosh, re_level_arg]
  have h2 := hmD _ ⟨⟨level_mem_curve hr hu.1 θ, by
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 (by
      rw [abs_of_pos hu.1, abs_one]; exact hu1)) zero_le_two⟩, hV⟩
  rw [h1] at h2
  have h3 := hδm (show dist u 0 < δ by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hu.1]
    linarith [hu.2.trans (min_le_right _ _)])
  linarith

end Knot.SpineModel

end
