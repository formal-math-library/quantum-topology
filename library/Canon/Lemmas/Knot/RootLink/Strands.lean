/-
The strands cut out on the sphere by a polynomial of small scale.
-/
import Canon.Lemmas.Knot.RootLink.Strip
import Canon.Lemmas.Analysis.StripZero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The strands on the sphere

Over the strip, the points `(z, w) = (exp (η sin s + i θ), ε u)` with `u` a root lie on the unit
sphere where `height` vanishes.  For small `ε` this happens once on each segment across the
strip, near its middle.

## Main results

* `Knot.RootLink.Strip.exists_strands`: the zero `S b θ` across the strip and its estimates.
* `Knot.RootLink.Strip.exists_eq_of_eval_eq_zero`: every zero of the polynomial on the sphere.
-/

open scoped ContDiff InnerProductSpace
open Set

noncomputable section

namespace Knot.RootLink.Strip

variable {n : ℕ} {A : Fin n → Polynomial ℂ} {π : Equiv.Perm (Fin n)} (D : Strip A π)

/-- The squared norm less one of the point over `(s, θ)` of the sheet `b`. -/
def height (ε : ℝ) (b : Fin n) (θ s : ℝ) : ℝ :=
  Real.exp (2 * D.η * Real.sin s) + ε ^ 2 * ‖D.root b (s, θ)‖ ^ 2 - 1

/-- The derivative of `height` across the strip. -/
def height' (ε : ℝ) (b : Fin n) (θ s : ℝ) : ℝ :=
  Real.exp (2 * D.η * Real.sin s) * (2 * D.η * Real.cos s) +
    ε ^ 2 * (2 * ⟪D.root b (s, θ), D.root' b (s, θ)⟫_ℝ)

/-- A lower bound of the derivative of the radial part. -/
def slope : ℝ := 2 * D.η * Real.cos 1 * Real.exp (-(2 * D.η))

/-- The slope is positive. -/
theorem slope_pos : 0 < D.slope := by
  have := D.η_pos
  have := Real.cos_one_pos
  rw [slope]
  positivity

/-- The conditions on the scale under which the strands are cut out. -/
structure IsSmall (ε : ℝ) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  mul_bound : ε * D.bound ≤ 1 / 2
  sq_bound : (ε * D.bound) ^ 2 < 1 - Real.exp (-(2 * D.η * Real.sin 1))
  sq_bound' : ε ^ 2 * (2 * (D.bound * D.bound')) ≤ D.slope / 2

/-- The roots over the strip are bounded. -/
theorem norm_root_le (b : Fin n) (p : ℝ × ℝ) : ‖D.root b p‖ ≤ D.bound :=
  D.norm_le_bound _ _ (D.norm_stripPoint_le p) ((D.isRoots p).eval_apply b)

/-- The derivative of the height across the strip. -/
theorem hasDerivAt_height (ε : ℝ) (b : Fin n) (θ s : ℝ) :
    HasDerivAt (D.height ε b θ) (D.height' ε b θ s) s :=
  ((((Real.hasDerivAt_sin s).const_mul (2 * D.η)).exp).add
    ((D.hasDerivAt_root b s θ).norm_sq.const_mul (ε ^ 2))).sub_const 1

/-- The height is smooth in the angle and the place across the strip. -/
theorem contDiff_height (ε : ℝ) (b : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => D.height ε b p.1 p.2 :=
  ((((contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).exp).add
    (contDiff_const.mul (((D.contDiff_root b).comp (contDiff_snd.prodMk contDiff_fst)).norm_sq ℝ)))
    ).sub contDiff_const

/-- For a small scale the height increases across the strip. -/
theorem half_slope_le_height' {ε : ℝ} (hε : D.IsSmall ε) (b : Fin n) (θ : ℝ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : D.slope / 2 ≤ D.height' ε b θ s := by
  have hη := D.η_pos
  have hcos : Real.cos 1 ≤ Real.cos s := by
    rw [← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith [Real.pi_gt_three])
      (abs_le.2 hs)
  have hexp : Real.exp (-(2 * D.η)) ≤ Real.exp (2 * D.η * Real.sin s) :=
    Real.exp_le_exp.2 (by nlinarith [Real.neg_one_le_sin s])
  have h1 : D.slope ≤ Real.exp (2 * D.η * Real.sin s) * (2 * D.η * Real.cos s) := by
    have := Real.cos_one_pos
    calc D.slope = Real.exp (-(2 * D.η)) * (2 * D.η * Real.cos 1) := by rw [slope]; ring
      _ ≤ _ := mul_le_mul hexp (by nlinarith) (by positivity) (Real.exp_pos _).le
  have h2 : |⟪D.root b (s, θ), D.root' b (s, θ)⟫_ℝ| ≤ D.bound * D.bound' :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (D.norm_root_le b _)
      (D.norm_root'_le b s hs θ) (norm_nonneg _) (by linarith [D.one_le_bound]))
  have h3 : -(ε ^ 2 * (2 * (D.bound * D.bound'))) ≤
      ε ^ 2 * (2 * ⟪D.root b (s, θ), D.root' b (s, θ)⟫_ℝ) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h2).1]) (sq_nonneg ε)
  have := hε.sq_bound'
  rw [height']
  linarith

/-- A full turn relabels the heights. -/
theorem height_shift (ε : ℝ) (b : Fin n) (θ s : ℝ) :
    D.height ε b (θ + 2 * Real.pi) s = D.height ε (π b) θ s := by
  simp only [height, D.root_shift]

/-- **The strands.** For a small scale every segment across the strip meets the sphere once, at
a point depending smoothly on the angle and near the middle. -/
theorem exists_strands {ε : ℝ} (hε : D.IsSmall ε) :
    ∃ S : Fin n → ℝ → ℝ, (∀ b, ContDiff ℝ ∞ (S b)) ∧
      (∀ b θ, S b θ ∈ Icc (-1 : ℝ) 1 ∧ D.height ε b θ (S b θ) = 0) ∧
      (∀ b θ, ∀ s ∈ Icc (-1 : ℝ) 1, D.height ε b θ s = 0 → s = S b θ) ∧
      (∀ b θ, S b (θ + 2 * Real.pi) = S (π b) θ) ∧
      ∀ b θ, ‖D.root b (S b θ, θ) - D.root b (0, θ)‖ ≤
        D.bound' * (2 * (ε * D.bound) ^ 2 / D.slope) := by
  have hη := D.η_pos
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hsq : ∀ b p, ε ^ 2 * ‖D.root b p‖ ^ 2 ≤ (ε * D.bound) ^ 2 := fun b p => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hε.pos.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (D.norm_root_le b p) hε.pos.le) 2
  have hlo : ∀ b θ, D.height ε b θ (-1) < 0 := fun b θ => by
    have h1 := hsq b (-1, θ)
    have h2 := hε.sq_bound
    rw [height, Real.sin_neg, mul_neg]
    linarith
  have hhi : ∀ b θ, 0 < D.height ε b θ 1 := fun b θ => by
    have h1 : 1 < Real.exp (2 * D.η * Real.sin 1) := Real.one_lt_exp_iff.2 (by positivity)
    have h2 : 0 ≤ ε ^ 2 * ‖D.root b (1, θ)‖ ^ 2 := by positivity
    rw [height]
    linarith
  choose S hS hS0 huniq using fun b => exists_contDiff_strip_zero (h := D.height ε b)
    (h' := D.height' ε b) (show (-1 : ℝ) < 1 by norm_num) (D.contDiff_height ε b)
    (fun θ s _ => D.hasDerivAt_height ε b θ s)
    (fun θ s hs => (half_pos D.slope_pos).trans_le (D.half_slope_le_height' hε b θ hs))
    (hlo b) (hhi b)
  have hmem : ∀ b θ, S b θ ∈ Icc (-1 : ℝ) 1 := fun b θ => Ioo_subset_Icc_self (hS0 b θ).1
  refine ⟨S, hS, fun b θ => ⟨hmem b θ, (hS0 b θ).2⟩, huniq, fun b θ => ?_, fun b θ => ?_⟩
  · refine huniq (π b) θ _ (hmem b _) ?_
    rw [← height_shift]
    exact (hS0 b _).2
  have h0 : D.height ε b θ 0 = ε ^ 2 * ‖D.root b (0, θ)‖ ^ 2 := by simp [height]
  have hmean : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, x ≤ y →
      D.slope / 2 * (y - x) ≤ D.height ε b θ y - D.height ε b θ x :=
    (convex_Icc (-1 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
      (fun s _ => (D.hasDerivAt_height ε b θ s).continuousAt.continuousWithinAt)
      (fun s _ => (D.hasDerivAt_height ε b θ s).differentiableAt.differentiableWithinAt)
      fun s hs => by
        rw [(D.hasDerivAt_height ε b θ s).deriv]
        exact D.half_slope_le_height' hε b θ (interior_subset hs)
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm := D.slope_pos
  have hSle : |S b θ| ≤ 2 * (ε * D.bound) ^ 2 / D.slope := by
    rw [le_div_iff₀ hm]
    have hb := hsq b (0, θ)
    have hnn : 0 ≤ ε ^ 2 * ‖D.root b (0, θ)‖ ^ 2 := by positivity
    rcases le_total (S b θ) 0 with hle | hle
    · have h := hmean _ (hmem b θ) 0 hzero hle
      rw [h0, (hS0 b θ).2] at h
      rw [abs_of_nonpos hle]
      linarith
    · have h := hmean 0 hzero _ (hmem b θ) hle
      rw [h0, (hS0 b θ).2] at h
      rw [abs_of_nonneg hle]
      linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hSle D.bound'_nonneg)
  simpa using (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (D.hasDerivAt_root b s θ).hasDerivWithinAt)
    (fun s hs => D.norm_root'_le b s hs θ) hzero (hmem b θ)

/-- Every zero of the polynomial on the sphere lies over the strip, on a strand. -/
theorem exists_eq_of_eval_eq_zero {ε : ℝ} (hε : D.IsSmall ε) {z w : ℂ}
    (hsphere : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) (h : MvPolynomial.eval ![z, w] (poly (ε : ℂ) A) = 0) :
    ∃ b θ, ∃ s ∈ Icc (-1 : ℝ) 1, D.height ε b θ s = 0 ∧ z = stripPoint D.η (s, θ) ∧
      w = ε * D.root b (s, θ) := by
  have hη := D.η_pos
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.pos.ne'
  have hw : w = ε * (w / ε) := (mul_div_cancel₀ w hε0).symm
  rw [hw, eval_poly, mul_eq_zero, or_iff_right (pow_ne_zero _ hε0)] at h
  have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg ‖w‖]
  have hu : ‖w‖ ≤ ε * D.bound := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.pos.le]
    exact mul_le_mul_of_nonneg_left (D.norm_le_bound z _ (by linarith) h) hε.pos.le
  have hu2 : ‖w‖ ^ 2 ≤ (ε * D.bound) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hu 2
  have hz2 : Real.exp (-(2 * D.η * Real.sin 1)) < ‖z‖ ^ 2 := by linarith [hε.sq_bound]
  have hz0 : 0 < ‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with h0 | h0
    · rw [← h0] at hz2
      linarith [Real.exp_pos (-(2 * D.η * Real.sin 1))]
    · exact h0
  set l := Real.log ‖z‖ / D.η with hl
  have hl0 : D.η * l = Real.log ‖z‖ := by rw [hl]; field_simp
  have hlo : -(Real.sin 1) ≤ l := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hz2
    rw [Real.log_exp, Real.log_pow] at h1
    rw [hl, le_div_iff₀ hη]
    push_cast at h1
    nlinarith
  have hhi : l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hz0.le hz1) hη.le
  have hl1 : -1 ≤ l := by linarith [Real.sin_le_one 1]
  have hsin : Real.sin (Real.arcsin l) = l := Real.sin_arcsin hl1 (by linarith)
  have hs : Real.arcsin l ∈ Icc (-1 : ℝ) 1 := by
    have hpi := Real.pi_gt_three
    have h1 : Real.arcsin (-(Real.sin 1)) = -1 := by
      rw [Real.arcsin_neg, Real.arcsin_sin (by linarith) (by linarith)]
    exact ⟨h1 ▸ Real.monotone_arcsin hlo, (Real.arcsin_nonpos.2 hhi).trans zero_le_one⟩
  have hz : z = stripPoint D.η (Real.arcsin l, z.arg) := by
    rw [stripPoint, hsin, hl0, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz0,
      Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨b, hb⟩ := ((D.isRoots (Real.arcsin l, z.arg)).eval_eq_zero_iff).1 (by rwa [← hz])
  have hwb : w = ε * D.root b (Real.arcsin l, z.arg) := by rw [← hb, ← hw]
  refine ⟨b, z.arg, _, hs, ?_, hz, hwb⟩
  rw [height, hsin, mul_assoc, hl0]
  rw [hwb, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.pos.le, mul_pow] at hsphere
  rw [two_mul, Real.exp_add, Real.exp_log hz0, ← sq]
  linarith

end Knot.RootLink.Strip
