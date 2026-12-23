/-
Links of the upper region beside a fixed link.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.Outline
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Links of the upper region beside a fixed link

The points above the plane off the caps of a plat can be moved away from the plane and from the
caps, until they are all in the upper region, in such a way that the points of the upper region stay
there. So the class of a link of the upper region beside a fixed link that avoids this region and
the plat is a linear function of its class in the skein module above the plane.

In the coordinates in which the caps are half circles about the `y`-axis, the move stretches the
distances from the nearer circle in the half planes through this axis, and raises the result.

## Main results

* `Canon.PlatModel.exists_linear_spaceClass`
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A map has an injective differential if it can be undone with the help of a function that is
seen, through a function with nonzero derivative, on the image. -/
private theorem injective_fderiv_of_recover {F : E → E} {s g : E → ℝ} {h : ℝ → ℝ}
    {G : E × ℝ → E} {x : E} {c : ℝ} (hF : DifferentiableAt ℝ F x) (hs : DifferentiableAt ℝ s x)
    (hG : DifferentiableAt ℝ G (F x, s x)) (hGe : ∀ᶠ y in 𝓝 x, G (F y, s y) = y)
    (hg : DifferentiableAt ℝ g (F x)) (hh : HasDerivAt h c (s x)) (hc : c ≠ 0)
    (hge : ∀ᶠ y in 𝓝 x, g (F y) = h (s y)) : Injective (fderiv ℝ F x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e1 := DFunLike.congr_fun (((hg.hasFDerivAt.comp x hF.hasFDerivAt).congr_of_eventuallyEq
    (hge.mono fun y hy => hy.symm)).unique (hh.comp_hasFDerivAt x hs.hasFDerivAt)) v
  have e2 := DFunLike.congr_fun (((hG.hasFDerivAt.comp x
    (hF.hasFDerivAt.prodMk hs.hasFDerivAt)).congr_of_eventuallyEq
      (hGe.mono fun y hy => hy.symm)).unique (hasFDerivAt_id x)) v
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero, smul_apply, smul_eq_mul] at e1
  simpa [hv, (mul_eq_zero.1 e1.symm).resolve_left hc, ← Prod.zero_eq_mk] using e2.symm

/-! ### The stretch -/

/-- The distance from the `y`-axis. -/
private def axisDist (p : E) : ℝ := √(p 0 ^ 2 + p 2 ^ 2)

/-- The square of the distance from the nearer unit circle about the `y`-axis in `y = ± 1`. -/
private def cupDistSq (p : E) : ℝ := (axisDist p - 1) ^ 2 + (|p 1| - 1) ^ 2

/-- The square `s` of a distance, pushed off zero at the time `u`. -/
private def tubeHeight (u s : ℝ) : ℝ := (1 - u) * s + u * pushHeight s

/-- The factor by which the distances are stretched at the time `u`. -/
private def tubeFactor (u s : ℝ) : ℝ := √(tubeHeight u s / s)

/-- The stretch by `k` of the distances from the two circles in half planes through the axis. -/
private def tubeStretch (k : ℝ) (p : E) : E :=
  !₂[(1 + (axisDist p - 1) * k) / axisDist p * p 0, (1 + (|p 1| - 1) * k) / |p 1| * p 1,
    (1 + (axisDist p - 1) * k) / axisDist p * p 2]

variable {p : E} {k l u s t ε : ℝ}

private theorem axisDist_pos (hp : 0 < p 2) : 0 < axisDist p := sqrt_pos.2 (by positivity)

private theorem axisDist_tubeStretch (hp : 0 < p 2) (hk : 0 < 1 + (axisDist p - 1) * k) :
    axisDist (tubeStretch k p) = 1 + (axisDist p - 1) * k := by
  have h := axisDist_pos hp
  have e : axisDist p ^ 2 = p 0 ^ 2 + p 2 ^ 2 := sq_sqrt (by positivity)
  rw [axisDist, sqrt_eq_iff_mul_self_eq_of_pos hk]
  simp only [tubeStretch, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  linear_combination e

private theorem abs_tubeStretch (hp : p 1 ≠ 0) (hk : 0 < 1 + (|p 1| - 1) * k) :
    |tubeStretch k p 1| = 1 + (|p 1| - 1) * k := by
  have h := abs_pos.2 hp
  simp only [tubeStretch, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val]
  rw [abs_mul, abs_div, abs_abs, abs_of_pos hk, div_mul_cancel₀ _ h.ne']

private theorem tubeStretch_one (hp : 0 < p 2) : tubeStretch 1 p = p := by
  have h := axisDist_pos hp
  ext i
  fin_cases i
  · simp [tubeStretch, h.ne']
  · by_cases h1 : p 1 = 0 <;> simp [tubeStretch, h1]
  · simp [tubeStretch, h.ne']

private theorem tubeStretch_tubeStretch (hp : 0 < p 2) (hk : 0 < 1 + (axisDist p - 1) * k)
    (hk' : p 1 ≠ 0 → 0 < 1 + (|p 1| - 1) * k) :
    tubeStretch l (tubeStretch k p) = tubeStretch (k * l) p := by
  have h := axisDist_pos hp
  have e := axisDist_tubeStretch hp hk
  have e1 : |p 1| ≠ 0 → |tubeStretch k p 1| = 1 + (|p 1| - 1) * k := fun h =>
    abs_tubeStretch (abs_ne_zero.1 h) (hk' (abs_ne_zero.1 h))
  ext i
  fin_cases i
  · simp only [tubeStretch] at e ⊢
    simp [e]
    field_simp
  · by_cases h1 : p 1 = 0
    · simp [tubeStretch, h1]
    have h2 := abs_ne_zero.2 h1
    have h3 := hk' h1
    have h4 := e1 h2
    simp only [tubeStretch] at h4 ⊢
    simp at h4 ⊢
    rw [h4]
    field_simp
    ring
  · simp only [tubeStretch] at e ⊢
    simp [e]
    field_simp

private theorem isHeightMap_tubeHeight (hu : u ∈ Icc (0 : ℝ) 1) : IsHeightMap (tubeHeight u) :=
  isHeightMap_id.combine isHeightMap_pushHeight hu.1 hu.2

private theorem tubeFactor_pos (hu : u ∈ Icc (0 : ℝ) 1) (hs : 0 < s) : 0 < tubeFactor u s :=
  sqrt_pos.2 (div_pos ((isHeightMap_tubeHeight hu).pos s hs) hs)

private theorem tubeFactor_sq (hu : u ∈ Icc (0 : ℝ) 1) (hs : 0 < s) :
    tubeFactor u s ^ 2 * s = tubeHeight u s := by
  rw [tubeFactor, sq_sqrt (div_pos ((isHeightMap_tubeHeight hu).pos s hs) hs).le,
    div_mul_cancel₀ _ hs.ne']

private theorem tubeFactor_of_le (hs : 1 / 4 ≤ s) : tubeFactor u s = 1 := by
  rw [tubeFactor, tubeHeight, isHeightMap_pushHeight.eq_self s hs, ← add_mul, sub_add_cancel,
    one_mul, div_self (by linarith), sqrt_one]

private theorem abs_tubeHeight_sub_le (hu : u ∈ Icc (0 : ℝ) 1) (hs : 0 < s) :
    |tubeHeight u s - s| ≤ u / 16 := by
  rw [show tubeHeight u s - s = u * (pushHeight s - s) by rw [tubeHeight]; ring, abs_mul,
    abs_of_nonneg hu.1, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hu.1
  rcases le_total (1 / 4) s with h | h
  · rw [isHeightMap_pushHeight.eq_self s h, sub_self, abs_zero]
    norm_num
  · have h0 : 0 ≤ pushWeight s := smoothTransition.nonneg _
    have h1 : pushWeight s ≤ 1 := smoothTransition.le_one _
    rw [show pushHeight s - s = (1 - pushWeight s) * (1 / 16 - s / 2) by rw [pushHeight]; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    have : |1 / 16 - s / 2| ≤ 1 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 / 16 - s / 2)]

/-- Stretched distances from the axis and from the plane `y = 0` stay positive. -/
private theorem stretch_pos (hu : u ∈ Icc (0 : ℝ) 1) (hs : 0 < s) (ht : (t - 1) ^ 2 ≤ s)
    (ht0 : 0 < t) : 0 < 1 + (t - 1) * tubeFactor u s := by
  rcases le_total s (1 / 4) with h | h
  · have h' : ((t - 1) * tubeFactor u s) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow]
      nlinarith [tubeFactor_sq hu hs, mul_le_mul_of_nonneg_right ht (sq_nonneg (tubeFactor u s)),
        (isHeightMap_tubeHeight hu).le_quarter hs h]
    linarith [(abs_le.1 (abs_le_of_sq_le_sq h' (by norm_num))).1]
  · rw [tubeFactor_of_le h]
    linarith

private theorem le_cupDistSq : (axisDist p - 1) ^ 2 ≤ cupDistSq p ∧ (|p 1| - 1) ^ 2 ≤ cupDistSq p :=
  ⟨le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)⟩

private theorem one_le_cupDistSq (h : p 1 = 0) : 1 ≤ cupDistSq p := by
  refine le_trans ?_ le_cupDistSq.2
  simp [h]

/-- The points off the two circles, stretched away from them at the time `u`. -/
private def tubeMove (u : ℝ) (p : E) : E := tubeStretch (tubeFactor u (cupDistSq p)) p

private theorem tubeMove_of_le (hp : 0 < p 2) (h : 1 / 4 ≤ cupDistSq p) : tubeMove u p = p := by
  rw [tubeMove, tubeFactor_of_le h, tubeStretch_one hp]

private theorem tubeMove_two (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2) (hD : 0 < cupDistSq p) :
    0 < tubeMove u p 2 := by
  have h := axisDist_pos hp
  have h' := stretch_pos hu hD le_cupDistSq.1 h
  simp only [tubeMove, tubeStretch, PiLp.toLp_apply, Matrix.cons_val]
  positivity

private theorem cupDistSq_tubeMove (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2)
    (hD : 0 < cupDistSq p) : cupDistSq (tubeMove u p) = tubeHeight u (cupDistSq p) := by
  by_cases h1 : p 1 = 0
  · have h4 : 1 / 4 ≤ cupDistSq p := by linarith [one_le_cupDistSq h1]
    rw [tubeMove_of_le hp h4, (isHeightMap_tubeHeight hu).eq_self _ h4]
  · have e := axisDist_tubeStretch hp (stretch_pos hu hD le_cupDistSq.1 (axisDist_pos hp))
    have e1 := abs_tubeStretch h1 (stretch_pos hu hD le_cupDistSq.2 (abs_pos.2 h1))
    rw [← tubeFactor_sq hu hD, cupDistSq, tubeMove, e, e1]
    nth_rw 4 [cupDistSq]
    ring

private theorem tubeStretch_tubeMove (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2)
    (hD : 0 < cupDistSq p) :
    tubeStretch (tubeFactor u (cupDistSq p))⁻¹ (tubeMove u p) = p := by
  rw [tubeMove, tubeStretch_tubeStretch hp (stretch_pos hu hD le_cupDistSq.1 (axisDist_pos hp))
    fun h1 => stretch_pos hu hD le_cupDistSq.2 (abs_pos.2 h1),
    mul_inv_cancel₀ (tubeFactor_pos hu hD).ne', tubeStretch_one hp]

/-! ### The move in space -/

/-- The positive heights, raised. -/
private def raise (ε : ℝ) (p : E) : E := !₂[p 0, p 1, √(p 2 ^ 2 + ε)]

private theorem raise_raise (hp : 0 < p 2) (hε : 0 ≤ ε) : raise (-ε) (raise ε p) = p := by
  have h : √(√(p 2 ^ 2 + ε) ^ 2 + -ε) = p 2 := by
    rw [sq_sqrt (by positivity), add_neg_cancel_right, sqrt_sq hp.le]
  ext i
  fin_cases i
  · rfl
  · rfl
  · simpa [raise] using h

private theorem raise_two (hp : 0 < p 2) (hε : 0 ≤ ε) : 0 < raise ε p 2 := by
  simp only [raise, PiLp.toLp_apply, Matrix.cons_val]
  positivity

/-- A raised point comes closer to the circles by little only. -/
private theorem le_cupDistSq_raise (hp : 0 < p 2) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 32) :
    min (1 / 5) (cupDistSq p - ε) ≤ cupDistSq (raise ε p) := by
  have hr := axisDist_pos hp
  have e : axisDist p ^ 2 = p 0 ^ 2 + p 2 ^ 2 := sq_sqrt (by positivity)
  have e' : axisDist (raise ε p) ^ 2 = axisDist p ^ 2 + ε := by
    rw [axisDist, sq_sqrt (by positivity), e]
    simp only [raise, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero]
    rw [sq_sqrt (by positivity)]
    ring
  have hr' : 0 < axisDist (raise ε p) := axisDist_pos (raise_two hp h0)
  have hy : raise ε p 1 = p 1 := rfl
  rw [cupDistSq, cupDistSq, hy]
  rcases le_total (1 / 2) (axisDist p) with h | h
  · refine (min_le_right _ _).trans ?_
    have hle : axisDist p ≤ axisDist (raise ε p) := by
      refine le_of_sq_le_sq ?_ hr'.le
      linarith
    nlinarith
  · refine (min_le_left _ _).trans ?_
    have : axisDist (raise ε p) ≤ 11 / 20 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      nlinarith
    nlinarith [sq_nonneg (|p 1| - 1)]

/-- The move of the points above the plane off the two circles, at the time `u`. -/
private def cupMove (u : ℝ) (p : E) : E := raise (u / 32) (tubeMove u p)

private theorem cupMove_two (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2) (hD : 0 < cupDistSq p) :
    0 < cupMove u p 2 :=
  raise_two (tubeMove_two hu hp hD) (by linarith [hu.1])

private theorem le_cupDistSq_cupMove (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2)
    (hD : 0 < cupDistSq p) :
    min (1 / 5) ((1 - u) * cupDistSq p + u / 32) ≤ cupDistSq (cupMove u p) := by
  refine le_trans (min_le_min le_rfl ?_) (le_cupDistSq_raise (tubeMove_two hu hp hD)
    (by linarith [hu.1]) (by linarith [hu.2]))
  rw [cupDistSq_tubeMove hu hp hD, tubeHeight]
  nlinarith [sixteenth_lt_pushHeight hD, hu.1]

private theorem cupDistSq_cupMove_pos (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2)
    (hD : 0 < cupDistSq p) : 0 < cupDistSq (cupMove u p) := by
  refine lt_of_lt_of_le (lt_min (by norm_num) ?_) (le_cupDistSq_cupMove hu hp hD)
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [hu.2]

/-- At the last time all points are in the upper region. -/
private theorem cupMove_one (hp : 0 < p 2) (hD : 0 < cupDistSq p) :
    sin (1 / 32) < cupMove 1 p 2 ∧ 1 / 6400 < cupDistSq (cupMove 1 p) := by
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · refine (sin_lt (by norm_num)).trans_le (le_sqrt_of_sq_le ?_)
    nlinarith [sq_nonneg (tubeMove 1 p 2)]
  · exact lt_of_lt_of_le (lt_min (by norm_num) (by norm_num)) (le_cupDistSq_cupMove hu hp hD)

/-- The upper region is kept. -/
private theorem cupMove_mem (hu : u ∈ Icc (0 : ℝ) 1) (hp : sin (1 / 32) < p 2)
    (hD : 1 / 6400 < cupDistSq p) :
    sin (1 / 32) < cupMove u p 2 ∧ 1 / 6400 < cupDistSq (cupMove u p) := by
  have hc := sin_inv_pos
  have hc' : sin (1 / 32) < 1 / 32 := sin_lt (by norm_num)
  have hp0 : 0 < p 2 := hc.trans hp
  have hD0 : 0 < cupDistSq p := by linarith
  refine ⟨lt_sqrt_of_sq_lt ?_, lt_of_lt_of_le (lt_min (by norm_num) ?_)
    (le_cupDistSq_cupMove hu hp0 hD0)⟩
  · rcases le_total (1 / 4) (cupDistSq p) with h | h
    · rw [tubeMove_of_le hp0 h]
      nlinarith [hu.1]
    · have hr := axisDist_pos hp0
      have hr1 : 1 / 2 ≤ axisDist p := by
        have := abs_le_of_sq_le_sq (le_cupDistSq.1.trans (h.trans
          (show (1 : ℝ) / 4 ≤ (1 / 2) ^ 2 by norm_num))) (by norm_num)
        linarith [(abs_le.1 this).1]
      set D := cupDistSq p
      set k := tubeFactor u D with hk
      have hk0 : 0 < k := tubeFactor_pos hu hD0
      have h1 : (D * (k - 1)) ^ 2 ≤ (u / 16) ^ 2 := by
        have h2 := sq_le_sq' (abs_le.1 (abs_tubeHeight_sub_le hu hD0)).1
          (abs_le.1 (abs_tubeHeight_sub_le hu hD0)).2
        refine le_trans ?_ h2
        rw [← tubeFactor_sq hu hD0, ← hk,
          show k ^ 2 * D - D = D * (k - 1) * (k + 1) by ring, mul_pow (D * (k - 1))]
        refine le_mul_of_one_le_right (sq_nonneg _) ?_
        nlinarith
      have h2 : ((axisDist p - 1) * (k - 1)) ^ 2 ≤ (5 * u) ^ 2 := by
        have h3 : D * ((axisDist p - 1) * (k - 1)) ^ 2 ≤ (D * (k - 1)) ^ 2 := by
          rw [mul_pow, mul_pow, sq D, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right le_cupDistSq.1 (sq_nonneg _)) hD0.le
        nlinarith [sq_nonneg ((axisDist p - 1) * (k - 1))]
      have h3 : -(5 * u) ≤ (axisDist p - 1) * (k - 1) :=
        (abs_le.1 (abs_le_of_sq_le_sq h2 (by linarith [hu.1]))).1
      have h4 : 1 - 10 * u ≤ (1 + (axisDist p - 1) * k) / axisDist p := by
        rw [le_div_iff₀ hr]
        nlinarith [hu.1]
      have h5 : tubeMove u p 2 = (1 + (axisDist p - 1) * k) / axisDist p * p 2 := rfl
      rw [h5]
      rcases le_or_gt (1 / 10) u with h10 | h10
      · nlinarith [sq_nonneg ((1 + (axisDist p - 1) * k) / axisDist p * p 2)]
      · have h6 : (1 - 10 * u) * sin (1 / 32) < (1 + (axisDist p - 1) * k) / axisDist p * p 2 :=
          (mul_lt_mul_of_pos_left hp (by linarith)).trans_le (mul_le_mul_of_nonneg_right h4 hp0.le)
        have h7 := pow_lt_pow_left₀ h6 (mul_nonneg (by linarith) hc.le) two_ne_zero
        have h8 : u * sin (1 / 32) ^ 2 ≤ u * (1 / 1024) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hu.1
        rw [show ((1 - 10 * u) * sin (1 / 32)) ^ 2 = sin (1 / 32) ^ 2 -
          20 * (u * sin (1 / 32) ^ 2) + 100 * (u ^ 2 * sin (1 / 32) ^ 2) by ring] at h7
        linarith [mul_nonneg (sq_nonneg u) (sq_nonneg (sin (1 / 32))), hu.1]
  · rcases hu.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [hu.2]

/-! ### Smoothness -/

private theorem contDiffAt_axisDist (hp : 0 < p 2) : ContDiffAt ℝ ∞ axisDist p :=
  ContDiffAt.sqrt (by fun_prop) (by positivity)

private theorem contDiffAt_cupDistSq (hp : 0 < p 2) (h1 : p 1 ≠ 0) :
    ContDiffAt ℝ ∞ cupDistSq p := by
  have h : ContDiffAt ℝ ∞ (fun p : E => |p 1|) p := ContDiffAt.abs (by fun_prop) h1
  exact (((contDiffAt_axisDist hp).sub contDiffAt_const).pow 2).add
    ((h.sub contDiffAt_const).pow 2)

private theorem continuous_cupDistSq : Continuous cupDistSq := by
  unfold cupDistSq axisDist
  fun_prop

private theorem contDiffAt_tubeFactor (hu : u ∈ Icc (0 : ℝ) 1) (hs : 0 < s) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => tubeFactor x.1 x.2) (u, s) := by
  have h := isHeightMap_pushHeight.contDiff
  have h' : ContDiff ℝ ∞ fun x : ℝ × ℝ => tubeHeight x.1 x.2 := by
    unfold tubeHeight
    fun_prop
  exact (h'.contDiffAt.div contDiffAt_snd hs.ne').sqrt
    (div_pos ((isHeightMap_tubeHeight hu).pos s hs) hs).ne'

private theorem contDiffAt_tubeStretch (hp : 0 < p 2) (h1 : p 1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × E => tubeStretch x.1 x.2) (k, p) := by
  have hr : ContDiffAt ℝ ∞ (fun x : ℝ × E => axisDist x.2) (k, p) :=
    ContDiffAt.comp (g := axisDist) (k, p) (contDiffAt_axisDist hp) contDiffAt_snd
  have hy : ContDiffAt ℝ ∞ (fun x : ℝ × E => |x.2 1|) (k, p) :=
    ContDiffAt.abs (by fun_prop) h1
  have hfr : ContDiffAt ℝ ∞ (fun x : ℝ × E => (1 + (axisDist x.2 - 1) * x.1) / axisDist x.2)
      (k, p) :=
    (contDiffAt_const.add ((hr.sub contDiffAt_const).mul contDiffAt_fst)).div hr
      (axisDist_pos hp).ne'
  have hfy : ContDiffAt ℝ ∞ (fun x : ℝ × E => (1 + (|x.2 1| - 1) * x.1) / |x.2 1|) (k, p) :=
    (contDiffAt_const.add ((hy.sub contDiffAt_const).mul contDiffAt_fst)).div hy (abs_ne_zero.2 h1)
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact hfr.mul (by fun_prop)
  · exact hfy.mul (by fun_prop)
  · exact hfr.mul (by fun_prop)

private theorem contDiffAt_raise (h : 0 < p 2 ^ 2 + ε) :
    ContDiffAt ℝ ∞ (fun x : ℝ × E => raise x.1 x.2) (ε, p) := by
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (by fun_prop : ContDiffAt ℝ ∞ (fun x : ℝ × E => x.2 0) (ε, p))
  · exact (by fun_prop : ContDiffAt ℝ ∞ (fun x : ℝ × E => x.2 1) (ε, p))
  · exact ContDiffAt.sqrt (f := fun x : ℝ × E => x.2 2 ^ 2 + x.1) (by fun_prop) h.ne'

private theorem eventually_tubeMove_eq (hp : 0 < p 2) (h1 : p 1 = 0) :
    ∀ᶠ x : ℝ × E in 𝓝 (u, p), tubeMove x.1 x.2 = x.2 := by
  have h2 : ∀ᶠ x : ℝ × E in 𝓝 (u, p), 0 < x.2 2 :=
    (by fun_prop : Continuous fun x : ℝ × E => x.2 2).continuousAt.eventually_const_lt hp
  have h4 : ∀ᶠ x : ℝ × E in 𝓝 (u, p), 1 / 4 < cupDistSq x.2 :=
    (continuous_cupDistSq.comp continuous_snd).continuousAt.eventually_const_lt
      (by show 1 / 4 < cupDistSq p; linarith [one_le_cupDistSq h1])
  filter_upwards [h2, h4] with x hx hx' using tubeMove_of_le hx hx'.le

private theorem contDiffAt_tubeMove (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2)
    (hD : 0 < cupDistSq p) : ContDiffAt ℝ ∞ (fun x : ℝ × E => tubeMove x.1 x.2) (u, p) := by
  by_cases h1 : p 1 = 0
  · exact contDiffAt_snd.congr_of_eventuallyEq (eventually_tubeMove_eq hp h1)
  · have hs : ContDiffAt ℝ ∞ (fun x : ℝ × E => cupDistSq x.2) (u, p) :=
      (contDiffAt_cupDistSq hp h1).comp (u, p) contDiffAt_snd
    have hk : ContDiffAt ℝ ∞ (fun x : ℝ × E => tubeFactor x.1 (cupDistSq x.2)) (u, p) :=
      ContDiffAt.comp (g := fun x : ℝ × ℝ => tubeFactor x.1 x.2)
        (f := fun x : ℝ × E => (x.1, cupDistSq x.2)) (u, p) (contDiffAt_tubeFactor hu hD)
        (contDiffAt_fst.prodMk hs)
    exact ContDiffAt.comp (g := fun x : ℝ × E => tubeStretch x.1 x.2)
      (f := fun x : ℝ × E => (tubeFactor x.1 (cupDistSq x.2), x.2)) (u, p)
      (contDiffAt_tubeStretch hp h1) (hk.prodMk contDiffAt_snd)

private theorem contDiffAt_cupMove (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2)
    (hD : 0 < cupDistSq p) : ContDiffAt ℝ ∞ (fun x : ℝ × E => cupMove x.1 x.2) (u, p) := by
  have h := tubeMove_two hu hp hD
  exact ContDiffAt.comp (g := fun x : ℝ × E => raise x.1 x.2)
    (f := fun x : ℝ × E => (x.1 / 32, tubeMove x.1 x.2)) (u, p)
    (contDiffAt_raise (by have := hu.1; positivity))
    ((contDiffAt_fst.div_const 32).prodMk (contDiffAt_tubeMove hu hp hD))

private theorem differentiableAt_raise (h : 0 < p 2 ^ 2 + ε) : DifferentiableAt ℝ (raise ε) p :=
  (ContDiffAt.comp (g := fun x : ℝ × E => raise x.1 x.2) (f := fun q : E => (ε, q)) p
    (contDiffAt_raise h) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

private theorem differentiableAt_raise_neg (hp : 0 < p 2) (hε : 0 ≤ ε) :
    DifferentiableAt ℝ (raise (-ε)) (raise ε p) := by
  refine differentiableAt_raise ?_
  simp only [raise, PiLp.toLp_apply, Matrix.cons_val]
  rw [sq_sqrt (by positivity), add_neg_cancel_right]
  positivity

private theorem differentiableAt_cupMove (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2)
    (hD : 0 < cupDistSq p) : DifferentiableAt ℝ (cupMove u) p :=
  (ContDiffAt.comp (g := fun x : ℝ × E => cupMove x.1 x.2) (f := fun q : E => (u, q)) p
    (contDiffAt_cupMove hu hp hD) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)

private theorem eventually_two_pos (hp : 0 < p 2) : ∀ᶠ y : E in 𝓝 p, 0 < y 2 :=
  (by fun_prop : Continuous fun y : E => y 2).continuousAt.eventually_const_lt hp

private theorem injective_fderiv_raise (hp : 0 < p 2) (hε : 0 ≤ ε) :
    Injective (fderiv ℝ (raise ε) p) :=
  injective_fderiv_of_recover (s := fun _ => 0) (g := fun _ => 0) (h := id) (c := 1)
    (G := fun x => raise (-ε) x.1) (differentiableAt_raise (by positivity))
    (differentiableAt_const _) (DifferentiableAt.comp (g := raise (-ε)) (f := Prod.fst) _
      (differentiableAt_raise_neg hp hε) differentiableAt_fst)
    ((eventually_two_pos hp).mono fun y hy => raise_raise hy hε) (differentiableAt_const _)
    (hasDerivAt_id _) one_ne_zero (.of_forall fun _ => rfl)

private theorem injective_fderiv_cupMove (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p 2)
    (hD : 0 < cupDistSq p) : Injective (fderiv ℝ (cupMove u) p) := by
  have hε : 0 ≤ u / 32 := by linarith [hu.1]
  by_cases h1 : p 1 = 0
  · have h : cupMove u =ᶠ[𝓝 p] raise (u / 32) :=
      (((Continuous.prodMk_right u).tendsto p).eventually (eventually_tubeMove_eq hp h1)).mono
        fun y hy => congrArg (raise (u / 32)) hy
    rw [h.fderiv_eq]
    exact injective_fderiv_raise hp hε
  · have hD' : ∀ᶠ y in 𝓝 p, 0 < y 2 ∧ 0 < cupDistSq y :=
      (eventually_two_pos hp).and (continuous_cupDistSq.continuousAt.eventually_const_lt hD)
    have h2 := tubeMove_two hu hp hD
    have h3 : tubeMove u p 1 ≠ 0 := by
      have h4 := stretch_pos hu hD le_cupDistSq.2 (abs_pos.2 h1)
      exact abs_pos.1 (by rw [tubeMove, abs_tubeStretch h1 h4]; exact h4)
    have hb : raise (-(u / 32)) (cupMove u p) = tubeMove u p := raise_raise h2 hε
    have hr := differentiableAt_raise_neg h2 hε
    refine injective_fderiv_of_recover (s := cupDistSq)
      (g := fun y => cupDistSq (raise (-(u / 32)) y)) (h := tubeHeight u)
      (G := fun x => tubeStretch (tubeFactor u x.2)⁻¹ (raise (-(u / 32)) x.1))
      (differentiableAt_cupMove hu hp hD)
      ((contDiffAt_cupDistSq hp h1).differentiableAt (by simp)) ?_
      (hD'.mono fun y hy => ?_) ?_
      ((isHeightMap_tubeHeight hu).contDiff.differentiable (by simp) _).hasDerivAt
      ((isHeightMap_tubeHeight hu).deriv_pos _ hD).ne' (hD'.mono fun y hy => ?_)
    · refine DifferentiableAt.comp (g := fun x : ℝ × E => tubeStretch x.1 x.2)
        (f := fun x : E × ℝ => ((tubeFactor u x.2)⁻¹, raise (-(u / 32)) x.1)) _ ?_
        (DifferentiableAt.prodMk (DifferentiableAt.inv ?_ (tubeFactor_pos hu hD).ne')
          (DifferentiableAt.comp (g := raise (-(u / 32))) (f := Prod.fst) _ hr
            differentiableAt_fst))
      · simp only [hb]
        exact (contDiffAt_tubeStretch h2 h3).differentiableAt (by simp)
      · exact (ContDiffAt.comp (g := fun x : ℝ × ℝ => tubeFactor x.1 x.2)
          (f := fun x : E × ℝ => (u, x.2)) (cupMove u p, cupDistSq p) (contDiffAt_tubeFactor hu hD)
          (contDiffAt_const.prodMk contDiffAt_snd)).differentiableAt (by simp)
    · show tubeStretch (tubeFactor u (cupDistSq y))⁻¹ (raise (-(u / 32)) (cupMove u y)) = y
      rw [cupMove, raise_raise (tubeMove_two hu hy.1 hy.2) hε, tubeStretch_tubeMove hu hy.1 hy.2]
    · refine DifferentiableAt.comp (g := cupDistSq) _ ?_ hr
      rw [hb]
      exact (contDiffAt_cupDistSq h2 h3).differentiableAt (by simp)
    · show cupDistSq (raise (-(u / 32)) (cupMove u y)) = _
      rw [cupMove, raise_raise (tubeMove_two hu hy.1 hy.2) hε, cupDistSq_tubeMove hu hy.1 hy.2]

/-! ### The move of the upper handlebody -/

private theorem straighten_mem_upperHandlebody :
    straighten p ∈ upperHandlebody ↔ 0 < p 2 ∧ 0 < cupDistSq p := by
  have h : cupDistSq p = 0 ↔ p ∈ cups := by
    rw [cupDistSq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
    exact and_congr sqrt_eq_one ((abs_eq zero_le_one).trans sq_eq_one_iff.symm)
  have h0 : 0 ≤ cupDistSq p := (sq_nonneg _).trans le_cupDistSq.1
  rw [h0.lt_iff_ne', Ne, h]
  exact and_congr_right fun _ => not_congr
    (show Injective straighten from straighten.injective).mem_set_image

private theorem transition_mem (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

private theorem straighten_symm_mem (x : upperHandlebody) :
    0 < straighten.symm (x : E) 2 ∧ 0 < cupDistSq (straighten.symm x) :=
  straighten_mem_upperHandlebody.1 (by rw [Diffeomorph.apply_symm_apply]; exact x.2)

/-- The upper handlebody, moved off the caps and the plane at the time `u`. -/
private def capMove (u : ℝ) (x : upperHandlebody) : upperHandlebody :=
  ⟨straighten (cupMove (smoothTransition u) (straighten.symm x)),
    straighten_mem_upperHandlebody.2 ⟨cupMove_two (transition_mem u) (straighten_symm_mem x).1
      (straighten_symm_mem x).2, cupDistSq_cupMove_pos (transition_mem u) (straighten_symm_mem x).1
      (straighten_symm_mem x).2⟩⟩

private theorem straighten_mem_upperRegion :
    straighten p ∈ upperRegion ↔ sin (1 / 32) < p 2 ∧ 1 / 6400 < cupDistSq p := by
  show _ ∧ 1 / 6400 < cupDistSq (straighten.symm (straighten p)) ↔ _
  rw [Diffeomorph.symm_apply_apply]
  rfl

private theorem capMove_one_mem (x : upperHandlebody) : (capMove 1 x : E) ∈ upperRegion := by
  have h := straighten_symm_mem x
  refine straighten_mem_upperRegion.2 ?_
  rw [smoothTransition.one]
  exact cupMove_one h.1 h.2

private theorem capMove_mem (u : ℝ) {x : upperHandlebody} (hx : (x : E) ∈ upperRegion) :
    (capMove u x : E) ∈ upperRegion :=
  straighten_mem_upperRegion.2 (cupMove_mem (transition_mem u) hx.1 hx.2)

private theorem cupMove_zero (hp : 0 < p 2) (hD : 0 < cupDistSq p) : cupMove 0 p = p := by
  have h : tubeFactor 0 (cupDistSq p) = 1 := by
    rw [tubeFactor, tubeHeight, sub_zero, one_mul, zero_mul, add_zero, div_self hD.ne', sqrt_one]
  rw [cupMove, tubeMove, h, tubeStretch_one hp]
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp [raise, sqrt_sq hp.le]

private theorem capMove_zero : capMove 0 = id := by
  funext x
  have h := straighten_symm_mem x
  refine Subtype.ext ?_
  show straighten (cupMove (smoothTransition 0) (straighten.symm x)) = x
  rw [smoothTransition.zero, cupMove_zero h.1 h.2, Diffeomorph.apply_symm_apply]

private theorem injOn_cupMove (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (cupMove u) {p | 0 < p 2 ∧ 0 < cupDistSq p} := by
  rintro p ⟨hp, hD⟩ q ⟨hq, hD'⟩ e
  have hε : 0 ≤ u / 32 := by linarith [hu.1]
  have e1 : tubeMove u p = tubeMove u q := by
    rw [← raise_raise (tubeMove_two hu hp hD) hε, ← raise_raise (tubeMove_two hu hq hD') hε]
    exact congrArg (raise (-(u / 32))) e
  have e2 : cupDistSq p = cupDistSq q := (isHeightMap_tubeHeight hu).strictMonoOn.injOn hD hD' (by
    rw [← cupDistSq_tubeMove hu hp hD, e1, cupDistSq_tubeMove hu hq hD'])
  rw [← tubeStretch_tubeMove hu hp hD, e1, e2, tubeStretch_tubeMove hu hq hD']

private theorem injective_capMove (u : ℝ) : Injective (capMove u) := fun x y e =>
  Subtype.ext (straighten.symm.injective (injOn_cupMove (transition_mem u) (straighten_symm_mem x)
    (straighten_symm_mem y) (straighten.injective (congrArg Subtype.val e))))

private theorem contMDiff_capMove :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun x : ℝ × upperHandlebody => capMove x.1 x.2 := by
  have hi : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E) ∞ fun x : ℝ × upperHandlebody =>
      (smoothTransition x.1, straighten.symm (x.2 : E)) :=
    (smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk_space
      (straighten.symm.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd))
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ ((fun y : ℝ × E => cupMove y.1 y.2) ∘
      fun x : ℝ × upperHandlebody => (smoothTransition x.1, straighten.symm (x.2 : E))) := fun x =>
    ContMDiffAt.comp x (contDiffAt_cupMove (transition_mem x.1) (straighten_symm_mem x.2).1
      (straighten_symm_mem x.2).2).contMDiffAt (hi x)
  exact contMDiff_upperHandlebody_iff.2 (straighten.contMDiff.comp hc)

private theorem contMDiff_capMove_apply (u : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (capMove u) :=
  ContMDiff.comp (g := fun x : ℝ × upperHandlebody => capMove x.1 x.2) (f := fun x => (u, x))
    contMDiff_capMove (contMDiff_const.prodMk contMDiff_id)

private theorem injective_mfderiv_capMove (u : ℝ) (x : upperHandlebody) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (capMove u) x) := by
  have h := straighten_symm_mem x
  let r : upperHandlebody → E := fun x => straighten.symm x
  have hr : MDifferentiable (𝓡 3) (𝓡 3) r :=
    (straighten.symm.contMDiff.comp contMDiff_subtype_val).mdifferentiable (by simp)
  have hri : Injective (mfderiv (𝓡 3) (𝓡 3) r x) := by
    rw [show r = straighten.symm ∘ Subtype.val from rfl, mfderiv_comp x
      (straighten.symm.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)), mfderiv_opens_val]
    exact (straighten.symm.mfderivToContinuousLinearEquiv (by simp) (x : E)).injective
  have hF : MDifferentiableAt (𝓡 3) (𝓡 3) (cupMove (smoothTransition u)) (r x) :=
    (differentiableAt_cupMove (transition_mem u) h.1 h.2).mdifferentiableAt
  refine Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) r (capMove u x)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp x (hr _)
    ((contMDiff_capMove_apply u).mdifferentiableAt (by simp)),
    show r ∘ capMove u = cupMove (smoothTransition u) ∘ r from
      funext fun y => straighten.symm_apply_apply _, mfderiv_comp x hF (hr _), mfderiv_eq_fderiv]
  exact (injective_fderiv_cupMove (transition_mem u) h.1 h.2).comp hri

private theorem isOrientationPreserving_capMove :
    IsOrientationPreserving upperOrientation upperOrientation (capMove 1) := fun x => by
  have hb : ∀ u, Bijective (differential (𝓡 3) (𝓡 3) (capMove u) x) := fun u =>
    ⟨injective_mfderiv_capMove u x, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 3) (𝓡 3) (capMove u) x).toLinearMap)).1
        (injective_mfderiv_capMove u x)⟩
  refine preservesOrientation_family (f := fun z : ℝ × upperHandlebody => capMove z.1 z.2)
    (fun u => (contMDiff_capMove.of_le (by simp)).contMDiffAt) hb _ upperOrientation ?_
  show PreservesOrientationAt _ _ (capMove 0) x
  rw [capMove_zero]
  exact isOrientationPreserving_id _ x

variable {R : Type*} [CommRing R] {K : Canon.Knot} {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
  {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}

/-- **Links of the upper region beside a fixed link.** The class of their union with a link off
this region and the plat depends linearly on their class in the upper handlebody. -/
theorem exists_linear_spaceClass (A : Rˣ) (hf : f '' endPoints = endPoints)
    (hK : K.1.image = platSet f) (hS : IsLinkIn (K.1.image ∪ upperRegion)ᶜ S) :
    ∃ Φ : SkeinModule upperOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A,
      ∀ V : FramedLink (𝓡 3) upperHandlebody,
        (∀ p ∈ V.image, (p : EuclideanSpace ℝ (Fin 3)) ∈ upperRegion) →
        Φ (SkeinModule.mk _ R A V) =
          spaceClass K R A (S ∪ tangentMap (𝓡 3) (𝓡 3) Subtype.val '' V.support) := by
  obtain ⟨L, hL⟩ := (hS.mono (compl_subset_compl.2 subset_union_left)).exists_complementLink
  let g : ℝ → upperHandlebody → K.sphereComplement := fun u => upperInclusion hf hK ∘ capMove u
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun x : ℝ × upperHandlebody => g x.1 x.2 :=
    (contMDiff_upperInclusion hf hK).comp contMDiff_capMove
  have hgs : ∀ u, ContMDiff (𝓡 3) (𝓡 3) ∞ (g u) := fun u =>
    (contMDiff_upperInclusion hf hK).comp (contMDiff_capMove_apply u)
  have hgi : ∀ u, Injective (g u) := fun u =>
    (injective_upperInclusion hf hK).comp (injective_capMove u)
  have hgo : IsOrientationPreserving upperOrientation K.complementOrientation (g 1) :=
    (isOrientationPreserving_upperInclusion hf hK).comp isOrientationPreserving_capMove
      ((contMDiff_upperInclusion hf hK).mdifferentiable (by simp))
      ((contMDiff_capMove_apply 1).mdifferentiable (by simp))
  have hoff : ∀ p ∈ L.image, ∀ u x, (capMove u x : E) ∈ upperRegion → p ≠ g u x := by
    rintro _ ⟨w, hw, rfl⟩ u x hx e
    obtain ⟨v, hv, e'⟩ : tangentMap (𝓡 3) (𝓡 3) Subtype.val w ∈
      tangentMap (𝓡 3) (𝓡 3) toSphereThree '' S := hL ▸ mem_image_of_mem _ hw
    have e'' : toSphereThree v.proj = toSphereThree (capMove u x : E) :=
      (congrArg Bundle.TotalSpace.proj e').trans (congrArg Subtype.val e)
    exact hS.proj_mem hv (.inr (toSphereThree_injective e'' ▸ hx))
  have hd : Disjoint L.image (range (g 1)) := disjoint_left.2 fun p hp => by
    rintro ⟨x, rfl⟩
    exact hoff _ hp 1 x (capMove_one_mem x) rfl
  refine ⟨SkeinModule.unionMap R A (hgs 1) (hgi 1) hgo L hd, fun V hV => ?_⟩
  have hdV : ∀ u, Disjoint (g u '' V.image) (id '' L.image) := fun u => disjoint_left.2 <| by
    rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, e⟩
    exact hoff p hp u x (capMove_mem u (hV x hx)) e
  have hLd : ∀ x : K.sphereComplement, Injective (mfderiv (𝓡 3) (𝓡 3) id x) := fun x => by
    rw [mfderiv_id]
    exact injective_id
  have hgd : ∀ u x, Injective (mfderiv (𝓡 3) (𝓡 3) (g u) x) := fun u x => by
    rw [mfderiv_comp x ((contMDiff_upperInclusion hf hK).mdifferentiableAt (by simp))
      ((contMDiff_capMove_apply u).mdifferentiableAt (by simp))]
    exact ((isOrientationPreserving_upperInclusion hf hK).injective_mfderiv _).comp
      (injective_mfderiv_capMove u x)
  have he : ∀ u, Disjoint (V.map (hgs u) (hgi u) (hgd u)).image
      (L.map contMDiff_id injective_id hLd).image := fun u => by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hdV u
  have hi := FramedLink.isIsotopic_union_families V L (g := g) (g' := fun _ => id) hg contMDiff_snd
    hgi (fun _ => injective_id) hgd (fun _ => hLd) hdV rfl rfl rfl rfl (he 0) (he 1)
  rw [SkeinModule.unionMap_mk, spaceClass_eq (F := (V.map (hgs 0) (hgi 0) (hgd 0)).union
    (L.map contMDiff_id injective_id hLd) (he 0))]
  · refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
      (.symm _ _ hi))
    rw [FramedLink.support_union, FramedLink.support_union, FramedLink.support_map L, tangentMap_id,
      image_id]
  · rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map, tangentMap_id,
      image_id, image_union, image_union, hL, union_comm, image_image, image_image]
    congr 1
    refine image_congr fun v _ => ?_
    rw [show g 0 = complementMap hK id (mapsTo_upperHandlebody hf) by
      simp only [g, capMove_zero]; rfl]
    exact tangentMap_val_complementMap hK contDiff_id _ v

end Canon.PlatModel
