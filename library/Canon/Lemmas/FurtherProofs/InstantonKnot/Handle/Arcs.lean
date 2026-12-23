/-
The handle as a family of arcs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Depth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The handle as a family of arcs

The points of the handle in the same direction from the ellipse are an arc from one end of the
handle to the other.  The coordinates `slide` of the handle take this arc to a ray: the direction is
that from the ellipse, and the norm grows along the arc.

## Main definitions

* `FurtherProofs.InstantonKnot.Handle.offset`: the position relative to the ellipse.
* `FurtherProofs.InstantonKnot.Handle.slide`: the coordinates of the handle.
* `FurtherProofs.InstantonKnot.Handle.tube`: the handle with its collar.

## Main results

* `FurtherProofs.InstantonKnot.Handle.contDiffAt_slide`,
  `FurtherProofs.InstantonKnot.Handle.eq_zero_of_fderiv`: the coordinates are smooth and regular.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

/-- The position relative to the ellipse. -/
def offset (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1, 2 * p.2 1, 2 * p.2 2]

/-- The sine of the angle round the ellipse. -/
def side (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ := 2 * p.2 0 / √(p.1 ^ 2 + 4 * p.2 0 ^ 2)

/-- The logarithm of the distance from the centre, for points of the plane. -/
def reach (s : ℝ) : ℝ := Real.log (8 * s / (1 - 2 * s)) / 2

/-- The coordinates of the handle. -/
def slide (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp (side p * reach (spread p) - Real.log (spread p) / 2) • offset p

/-- The handle, with a collar at its two ends. -/
def tube : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {p | level p = 0 ∧ spread p < 1 / 2}

variable {p p' : ℝ × EuclideanSpace ℝ (Fin 3)} {s : ℝ}

theorem norm_offset_sq (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ‖offset p‖ ^ 2 = spread p := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [offset, spread, Real.norm_eq_abs, sq_abs]
  simp
  ring

theorem sq_le_spread (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1) ^ 2 ≤ spread p := by
  rw [spread]
  nlinarith [sq_nonneg (p.2 1), sq_nonneg (p.2 2)]

theorem pos_of_spread_lt (h : spread p < 1 / 2) : 0 < p.1 ^ 2 + 4 * p.2 0 ^ 2 := by
  by_contra! h'
  nlinarith [sq_le_spread p]

theorem fst_nonneg (h : level p = 0) : 0 ≤ p.1 := by
  by_contra! h'
  have h1 := sub_eq_zero.1 h
  rw [ramp_of_le (by linarith)] at h1
  linarith [bump_nonneg p]

theorem spread_le (h : level p = 0) (h0 : 0 < p.1) : spread p ≤ 1 / 4 := by
  rw [spread_eq h h0]
  linarith [depth_nonneg p.1]

theorem le_spread (h : level p = 0) : 1 / 8 ≤ spread p := by
  rcases (fst_nonneg h).eq_or_lt with h0 | h0
  · have h1 := sub_eq_zero.1 h
    rw [← h0, ramp_eq_zero_iff.2 rfl, eq_comm, bump_eq_zero_iff] at h1
    linarith
  · rw [spread_eq h h0]
    linarith [depth_le p.1]

theorem deriv_ramp_of_half_le {t : ℝ} (h : 1 / 2 ≤ t) : deriv ramp t = 0 :=
  IsLocalMax.deriv_eq_zero (.of_forall fun s => (ramp_le_one s).trans (ramp_of_half_le h).ge)

theorem reach_le (h : 0 < s) (h' : s ≤ 1 / 4) : reach s ≤ 3 / 2 := by
  have h1 : 8 * s / (1 - 2 * s) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 8 * s / (1 - 2 * s) from
    div_pos (by linarith) (by linarith))
  rw [reach]
  linarith

theorem half_le (h : level p = 0) (h0 : 0 < p.1) : 1 / 2 ≤ p.1 ^ 2 + 4 * p.2 0 ^ 2 := by
  nlinarith [sq_le_spread p, spread_le h h0]

theorem reach_pos (h : 1 / 8 ≤ s) (h' : s < 1 / 2) : 0 < reach s := by
  refine half_pos (Real.log_pos ?_)
  rw [one_lt_div (by linarith)]
  linarith

theorem side_mul_sqrt (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    side p * √(p.1 ^ 2 + 4 * p.2 0 ^ 2) = 2 * p.2 0 := by
  rcases eq_or_ne (√(p.1 ^ 2 + 4 * p.2 0 ^ 2)) 0 with h | h
  · have h1 := Real.sqrt_eq_zero'.1 h
    rw [h, mul_zero, eq_comm, mul_eq_zero, or_iff_right two_ne_zero]
    nlinarith [sq_nonneg p.1, sq_nonneg (p.2 0)]
  · exact div_mul_cancel₀ _ h

theorem contDiffAt_side (h : spread p < 1 / 2) : ContDiffAt ℝ ∞ side p := by
  have hq := pos_of_spread_lt h
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 ^ 2 + 4 * p.2 0 ^ 2) p :=
    ((contDiff_fst.pow 2).add (contDiff_const.mul ((contDiff_coord 0).pow 2))).contDiffAt
  exact (contDiff_const.mul (contDiff_coord 0)).contDiffAt.div
    (h1.sqrt hq.ne') (Real.sqrt_ne_zero'.2 hq)

theorem contDiff_offset : ContDiff ℝ ∞ offset := contDiff_euclidean.2 fun i => by
  fin_cases i
  · exact ((contDiff_fst.pow 2).add (contDiff_const.mul ((contDiff_coord 0).pow 2))).sub
      contDiff_const
  · exact contDiff_const.mul (contDiff_coord 1)
  · exact contDiff_const.mul (contDiff_coord 2)

theorem contDiffAt_slide (h0 : 0 < spread p) (h : spread p < 1 / 2) : ContDiffAt ℝ ∞ slide p := by
  have h2 := contDiffAt_side h
  have h3 := contDiff_spread.contDiffAt (x := p)
  have h4 : ContDiffAt ℝ ∞ (fun p => reach (spread p)) p :=
    (((contDiffAt_const (c := 8).mul h3).div
      (contDiffAt_const (c := 1).sub (contDiffAt_const (c := 2).mul h3)) (by linarith)).log
        (div_pos (by linarith) (by linarith)).ne').div_const 2
  exact ((h2.mul h4).sub ((h3.log h0.ne').div_const 2)).exp.smul contDiff_offset.contDiffAt

theorem hasDerivAt_reach (h0 : 0 < s) (h : s < 1 / 2) :
    HasDerivAt reach (1 / (2 * s * (1 - 2 * s))) s := by
  have h1 : HasDerivAt (fun s : ℝ => 8 * s / (1 - 2 * s)) (8 / (1 - 2 * s) ^ 2) s := by
    refine (((hasDerivAt_id s).const_mul 8).div (((hasDerivAt_id s).const_mul 2).const_sub 1)
      (by simp; linarith)).congr_deriv ?_
    simp
    ring
  refine ((h1.log (div_pos (by linarith) (by linarith)).ne').div_const 2).congr_deriv ?_
  have h2 : 1 - 2 * s ≠ 0 := by linarith
  field_simp

/-- Along the arcs of the handle the height and the depth change in opposite directions. -/
private theorem eq_zero_of_relations {t x w S A ε a b S' r K : ℝ} (hw : 0 < w)
    (hwt : w ^ 2 = t ^ 2 + 4 * x ^ 2) (hS : S * w = 2 * x)
    (h1 : 2 * t * a + 8 * x * b = -ε * (w ^ 2 - 1)) (h2 : S' * A = S * ε)
    (h3 : S' * w + S * ((2 * t * a + 8 * x * b) / (2 * w)) = 2 * b) (h4 : r * a = K * ε)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hA : 0 < A) (hA' : 0 < t → A ≤ 3 / 2)
    (hw' : 0 < t → 1 / 2 ≤ w ^ 2) (hr : 0 ≤ r) (hr' : t = 0 → 0 < r) (hK : 0 < t → 0 < K) :
    ε = 0 := by
  have h5 : 2 * S' * w ^ 2 + S * (2 * t * a + 8 * x * b) = 4 * b * w := by
    field_simp at h3
    linear_combination h3
  have h6 : S ^ 2 * w ^ 2 = 4 * x ^ 2 := by linear_combination (S * w + 2 * x) * hS
  have h7 : (1 - S ^ 2) * w ^ 2 = t ^ 2 := by linear_combination hwt - h6
  have h8 : 2 * t * a * A = -ε * ((w ^ 2 - 1) * (1 - S ^ 2) * A + 2 * (S ^ 2 * w ^ 2)) := by
    linear_combination A * (1 - S ^ 2) * h1 + A * S * h5 - 2 * S * w ^ 2 * h2 + 4 * A * b * hS
  have h9 : 0 < (w ^ 2 - 1) * (1 - S ^ 2) * A + 2 * (S ^ 2 * w ^ 2) := by
    rcases ht.eq_or_lt with h | h
    · have h9 : 1 - S ^ 2 = 0 := by
        rw [← h, zero_pow two_ne_zero, mul_eq_zero] at h7
        exact h7.resolve_right (by positivity)
      have h10 : 0 < S ^ 2 := by linarith
      rw [h9, mul_zero, zero_mul, zero_add]
      positivity
    · have h9 := pow_le_pow_left₀ ht ht' 2
      have h10 : 0 ≤ 1 - S ^ 2 := nonneg_of_mul_nonneg_left (h7.symm ▸ sq_nonneg t) (by positivity)
      have h11 := mul_le_mul_of_nonneg_left (hw' h) h10
      have h12 : 0 ≤ (w ^ 2 - 1 / 2) * ((1 - S ^ 2) * A) :=
        mul_nonneg (sub_nonneg.2 (hw' h)) (mul_nonneg h10 hA.le)
      have h13 := mul_le_mul (show 1 - S ^ 2 ≤ 1 / 2 by linarith) (hA' h) hA.le (by norm_num)
      linarith [hw' h]
  have h10 : ε * (r * ((w ^ 2 - 1) * (1 - S ^ 2) * A + 2 * (S ^ 2 * w ^ 2)) + K * (2 * t * A)) =
      0 := by
    linear_combination r * h8 - 2 * t * A * h4
  refine (mul_eq_zero.1 h10).resolve_right (ne_of_gt ?_)
  rcases ht.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_mul, mul_zero, add_zero]
    exact mul_pos (hr' h.symm) h9
  · have := hK h
    positivity

/-- **The coordinates of the handle are regular.** -/
theorem eq_zero_of_fderiv {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tube)
    (h1 : fderiv ℝ level p v = 0) (h2 : fderiv ℝ slide p v = 0) : v = 0 := by
  obtain ⟨h0, h⟩ := hp
  have hσ : 0 < spread p := (by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread h0)
  have hσ' : 0 < 1 - 2 * spread p := by linarith
  have hL := reach_pos (le_spread h0) h
  have hq := pos_of_spread_lt h
  have h00 : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  have hx (i : Fin 3) : HasDerivAt (fun s : ℝ => (p + s • v).2 i) (v.2 i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 i)).const_add (p.2 i)
  have ht : HasDerivAt (fun s : ℝ => (p + s • v).1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hl {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hf : DifferentiableAt ℝ f p) :
      HasDerivAt (fun s : ℝ => f (p + s • v)) (fderiv ℝ f p v) 0 := by
    have h3 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
      rw [h00]
      exact hf.hasFDerivAt
    have h4 := h3.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    rwa [one_smul] at h4
  have hqd : HasDerivAt (fun s : ℝ => (p + s • v).1 ^ 2 + 4 * (p + s • v).2 0 ^ 2)
      (2 * p.1 * v.1 + 8 * p.2 0 * v.2 0) 0 :=
    ((ht.pow 2).add (((hx 0).pow 2).const_mul 4)).congr_deriv (by simp; ring)
  have hS := hl ((contDiffAt_side h).differentiableAt (by simp))
  have e1 := (hS.mul (hqd.sqrt (by rw [h00]; exact hq.ne'))).unique
    (((hx 0).const_mul 2).congr_of_eventuallyEq (.of_forall fun s => side_mul_sqrt (p + s • v)))
  have hσd := hl (contDiff_spread.differentiable (by simp) p)
  have hE : HasDerivAt (fun s : ℝ => Real.exp (side (p + s • v) * reach (spread (p + s • v)) -
      Real.log (spread (p + s • v)) / 2)) (Real.exp (side p * reach (spread p) -
        Real.log (spread p) / 2) * (fderiv ℝ side p v * reach (spread p) + side p *
          (1 / (2 * spread p * (1 - 2 * spread p)) * fderiv ℝ spread p v) -
            fderiv ℝ spread p v / spread p / 2)) 0 := by
    have hR : HasDerivAt reach (1 / (2 * spread p * (1 - 2 * spread p)))
        (spread (p + (0 : ℝ) • v)) := by
      rw [h00]
      exact hasDerivAt_reach hσ h
    refine ((hS.mul (hR.comp (0 : ℝ) hσd)).sub ((hσd.log (by rw [h00]; exact hσ.ne')).div_const
      2)).exp.congr_deriv ?_
    simp
  have hF (i : Fin 3) : HasDerivAt (fun s : ℝ => slide (p + s • v) i) 0 0 := by
    have h3 := hl ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp p
      ((contDiffAt_slide hσ h).differentiableAt (by simp)))
    rw [fderiv_comp p (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
      ((contDiffAt_slide hσ h).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, h2, map_zero] at h3
    exact h3
  have e2 := (hE.mul (hqd.sub_const 1)).unique (hF 0)
  have e3 := (hE.mul ((hx 1).const_mul 2)).unique (hF 1)
  have e4 := (hE.mul ((hx 2).const_mul 2)).unique (hF 2)
  simp only [h00] at e1 e2 e3 e4
  set S' := fderiv ℝ side p v
  set ε := S' * reach (spread p) + side p * (1 / (2 * spread p * (1 - 2 * spread p)) *
    fderiv ℝ spread p v) - fderiv ℝ spread p v / spread p / 2 with hε
  have hexp := Real.exp_pos (side p * reach (spread p) - Real.log (spread p) / 2)
  have f2 : 2 * p.1 * v.1 + 8 * p.2 0 * v.2 0 = -ε * (p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1) := by
    refine mul_left_cancel₀ hexp.ne' ?_
    linear_combination e2
  have f3 : v.2 1 = -ε * p.2 1 := by
    refine mul_left_cancel₀ hexp.ne' ?_
    linear_combination e3 / 2
  have f4 : v.2 2 = -ε * p.2 2 := by
    refine mul_left_cancel₀ hexp.ne' ?_
    linear_combination e4 / 2
  have f5 : fderiv ℝ spread p v = -ε * (2 * spread p) := by
    rw [fderiv_spread, f3, f4, spread]
    linear_combination 2 * (p.1 ^ 2 + 4 * p.2 0 ^ 2 - 1) * f2
  have f6 : S' * reach (spread p) = side p * ε / (1 - 2 * spread p) := by
    rw [f5] at hε
    field_simp at hε ⊢
    linear_combination -hε
  rw [fderiv_level, f5] at h1
  have hb (ht : 0 < p.1) : 0 < (1 / 4 - spread p)⁻¹ ^ 2 * bump p := by
    have h3 : 0 < bump p := sub_eq_zero.1 h0 ▸ ramp_pos ht
    have h4 : 1 / 4 - spread p ≠ 0 := fun h4 => h3.ne' (bump_eq_zero_iff.2 (sub_nonpos.1 h4.le))
    positivity
  have hε0 : ε = 0 := by
    rcases le_or_gt (1 / 2) p.1 with ht' | ht'
    · rw [deriv_ramp_of_half_le ht', zero_mul, zero_add] at h1
      have h3 := (mul_eq_zero.1 h1).resolve_left (hb (half_pos one_pos |>.trans_le ht')).ne'
      exact neg_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (mul_pos two_pos hσ).ne')
    · have hw := Real.sq_sqrt hq.le
      refine eq_zero_of_relations (Real.sqrt_pos.2 hq) hw (side_mul_sqrt p) (by rw [hw]; exact f2)
        (A := reach (spread p) * (1 - 2 * spread p)) ?_ e1
        (K := (1 / 4 - spread p)⁻¹ ^ 2 * bump p * (2 * spread p)) ?_ (fst_nonneg h0) ht'.le
        (mul_pos hL hσ') (fun ht => ?_) (fun ht => ?_) (monotone_ramp.deriv_nonneg (x := p.1))
        (fun ht => ?_) fun ht => mul_pos (hb ht) (mul_pos two_pos hσ)
      · rw [← mul_assoc, f6, div_mul_cancel₀ _ hσ'.ne']
      · linear_combination h1
      · exact (mul_le_of_le_one_right hL.le (by linarith)).trans
          (reach_le hσ (spread_le h0 ht))
      · exact hw.symm ▸ half_le h0 ht
      · rw [ht, deriv_ramp_zero]
        exact one_pos
  rw [hε0, mul_zero, zero_div, mul_eq_zero, or_iff_left hL.ne'] at f6
  rw [hε0, neg_zero, zero_mul] at f2 f3 f4 f5
  rw [f6, f2, zero_mul, zero_div, mul_zero, add_zero, eq_comm, mul_eq_zero,
    or_iff_right two_ne_zero] at e1
  rw [hε0, neg_zero, zero_mul, mul_zero, add_zero] at h1
  have h3 : v.1 = 0 := by
    rcases (fst_nonneg h0).eq_or_lt with ht' | ht'
    · rwa [← ht', deriv_ramp_zero, one_mul] at h1
    · rw [e1, mul_zero, add_zero] at f2
      exact (mul_eq_zero.1 f2).resolve_left (by positivity)
  refine Prod.ext h3 (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [e1, f3, f4]

end FurtherProofs.InstantonKnot.Handle
