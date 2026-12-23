/-
The first vector of the framing of the spun disc with holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookFrame
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunCircles
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunRotation

/-!
# The first vector of the framing of the spun disc with holes

A fan of a handlebody is a fan for a framing if its curves never point against the first vector of
the framing.  This file says where this vector points for the turned frame of the spun disc with
holes, in the coordinates of `ℝ² × ℝ²`.

## Main results

* `FurtherProofs.KuperbergHennings.dot_gradTurn_spunFrame`: the turned frame is orthogonal, with
  vectors of equal lengths.
* `FurtherProofs.KuperbergHennings.valDeriv_bookFrame_nonpos`: above the middle surface the first
  vector does not point upwards, except above the holes.
* `FurtherProofs.KuperbergHennings.exists_eq_slitCircle`: on the middle surface it is the upward
  normal only at the base points of the upper circles.
-/

open scoped Manifold ContDiff Topology Real
open Module Set Filter Kuperberg Manifold.SpunDomain
open DefectTQFT.SurgeryHQFT.OpenBook (norm_sub_slot_ge)

noncomputable section

namespace FurtherProofs.KuperbergHennings

section General

variable {f : Plane → ℝ} (h : IsDefining f) (s : h.Carrier → ℝ)

/-- The image of the vectors of the turned frame in the ambient space. -/
theorem valDeriv_gradTurn_spunFrame (y : h.Carrier) (a : Space) :
    valDeriv h y (gradTurn (spunFrame h) (height h) s y a) = spunVec f (h.val y)
      (quatTurn (fun i => s y * frameGradient (spunFrame h) (height h) y i) a) :=
  valDeriv_spunFrame h y _

/-- The vectors of the turned frame are orthogonal and have equal lengths. -/
theorem dot_gradTurn_spunFrame (y : h.Carrier) (a b : Space) :
    dot (valDeriv h y (gradTurn (spunFrame h) (height h) s y a))
        (valDeriv h y (gradTurn (spunFrame h) (height h) s y b)) =
      spunNormSq f (h.val y) * turnFactor (spunFrame h) (height h) s y ^ 2 * inner ℝ a b := by
  rw [valDeriv_gradTurn_spunFrame, valDeriv_gradTurn_spunFrame, dot_spunVec_spunVec, mul_assoc]
  congr 1
  rw [← quatNormSq_eq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, quatTurn_apply]
  simp [quatTurnMatrix, quatNormSq]
  ring

/-- The second coordinate of the first vector of the turned frame. -/
theorem valDeriv_gradTurn_fst (y : h.Carrier) :
    (valDeriv h y (gradTurn (spunFrame h) (height h) s y (EuclideanSpace.single 0 1))).1 1 =
      -((h.val y).2 1 * (1 + s y ^ 2 * (halfGrad f (h.val y).1 1 ^ 2 -
        halfGrad f (h.val y).1 0 ^ 2 - (h.val y).2 0 ^ 2))) -
        2 * s y * ((h.val y).2 0 ^ 2 + halfGrad f (h.val y).1 0 ^ 2) := by
  rw [valDeriv_gradTurn_spunFrame, frameGradient_spunFrame]
  simp [spunVec, quatTurn_apply, quatTurnMatrix]
  ring

/-- The last coordinate of the first vector of the turned frame. -/
theorem valDeriv_gradTurn_snd (y : h.Carrier) :
    (valDeriv h y (gradTurn (spunFrame h) (height h) s y (EuclideanSpace.single 0 1))).2 1 =
      turnFactor (spunFrame h) (height h) s y * halfGrad f (h.val y).1 1 := by
  rw [← mfderiv_height]
  refine (frameGradient_gradTurn (spunFrame h) (height h) s y 0).trans ?_
  rw [frameGradient_spunFrame]
  rfl

variable {h s} in
/-- The first vector of the turned frame is orthogonal to the middle surface only at the zeros of
the combing. -/
theorem isCombingZero_of_valDeriv_eq {y : h.Carrier} {r : ℝ} (hr : r ≠ 0)
    (hy : valDeriv h y (gradTurn (spunFrame h) (height h) s y (EuclideanSpace.single 0 1)) =
      (0, !₂[0, r])) : IsCombingZero (gradTurn (spunFrame h) (height h) s) (height h) y := by
  have h1 : ∀ i : Fin 3, i ≠ 0 →
      frameGradient (gradTurn (spunFrame h) (height h) s) (height h) y i = 0 := fun i hi => by
    have h2 := dot_gradTurn_spunFrame h s y (EuclideanSpace.single 0 1) (EuclideanSpace.single i 1)
    rw [hy, EuclideanSpace.inner_single_left] at h2
    simp [dot, hi.symm, hr] at h2
    exact (mfderiv_height h y _).trans h2
  exact ⟨h1 1 (by decide), h1 2 (by decide)⟩

end General

variable {n : ℕ}

/-- Near a hole the framing is turned by the height above its centre. -/
theorem turnFun_of_sq_lt {p : ℂ} {k : Fin n} (hp : ‖expand n p - k.val‖ ^ 2 < 3 / 800) :
    turnFun n p = -(25 / 9) * p.im * (3 - 800 * ‖expand n p - k.val‖ ^ 2) := by
  rw [turnFun, Finset.sum_eq_single k (fun j _ hj => max_eq_left ?_)
    fun hk => absurd (Finset.mem_univ k) hk, max_eq_right (by linarith)]
  have h1 : ‖expand n p - k.val‖ ≤ 1 / 15 := by nlinarith [norm_nonneg (expand n p - k.val)]
  have h2 := norm_sub_slot_ge h1 (j := j.val) fun e => hj (Fin.ext e)
  nlinarith [norm_nonneg (expand n p - j.val)]

/-- Near the holes the framing is turned by at most a right angle. -/
theorem turnFun_sq_mul_le (y : (isDefining_discFun n).Carrier) :
    turnFun n (toPlane.symm ((isDefining_discFun n).val y).1) ^ 2 *
      (halfGrad (fun p => discFun n (toPlane.symm p)) ((isDefining_discFun n).val y).1 0 ^ 2 +
        ((isDefining_discFun n).val y).2 0 ^ 2) ≤ 1 := by
  set p := ((isDefining_discFun n).val y).1 with hp
  set v := ((isDefining_discFun n).val y).2 with hv
  have hf : discFun n (toPlane.symm p) + ‖v‖ ^ 2 = 0 := (isDefining_discFun n).spinFun_val y
  have hv2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  by_cases hk : ∀ k : Fin n, 3 / 800 ≤ ‖expand n (toPlane.symm p) - k.val‖ ^ 2
  · rw [turnFun_eq_zero hk]
    norm_num
  push Not at hk
  obtain ⟨k, hk⟩ := hk
  rw [turnFun_of_sq_lt hk, (halfGrad_discFun_of_sq_lt hk).1, im_toPlane_symm]
  rw [discFun_of_sq_le hk.le, hv2] at hf
  obtain ⟨X, hX⟩ : ∃ X, X = 400 * ‖expand n (toPlane.symm p) - k.val‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = p 0 - (shrink n k.val).re := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (400 * (n + 1)) ^ 2 := ⟨_, rfl⟩
  have hN1 : 160000 ≤ N := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hXN : X = N * (a ^ 2 + p 1 ^ 2) := by
    have h0 : (shrink n (k.val : ℂ)).im = 0 := by simp [im_shrink]
    rw [hX, norm_expand_sub_slot, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, h0, re_toPlane_symm, im_toPlane_symm, hN, ha]
    ring
  rw [← hX] at hf
  rw [← ha, ← hN, show 800 * ‖expand n (toPlane.symm p) - k.val‖ ^ 2 = 2 * X by rw [hX]; ring]
  have hX1 : X < 3 / 2 := by linarith
  have hX2 : 1 ≤ X := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : (N * a * p 1) ^ 2 ≤ X ^ 2 / 4 := by
    rw [hXN]
    linarith [sq_nonneg (N * (a ^ 2 - p 1 ^ 2))]
  have h2 : (3 - 2 * X) ^ 2 ≤ 1 := by nlinarith
  have h3 : p 1 ^ 2 ≤ 1 / 100000 := by
    nlinarith [sq_nonneg (p 1), sq_nonneg a]
  have h4 : v 0 ^ 2 ≤ 9 / 50 := by nlinarith [sq_nonneg (v 1)]
  calc _ = (N * a * p 1) ^ 2 * (3 - 2 * X) ^ 2 +
        (25 / 9) ^ 2 * p 1 ^ 2 * (3 - 2 * X) ^ 2 * v 0 ^ 2 := by ring
    _ ≤ X ^ 2 / 4 * 1 + (25 / 9) ^ 2 * (1 / 100000) * 1 * (9 / 50) := by gcongr
    _ ≤ 1 := by nlinarith

/-- **Above the middle surface** the first vector does not point upwards in the page, or the point
is above a hole and the vector points to the middle surface. -/
theorem valDeriv_bookFrame_nonpos {y : (isDefining_discFun n).Carrier}
    (hy : 0 < height (isDefining_discFun n) y) :
    (valDeriv (isDefining_discFun n) y (bookFrame n y (EuclideanSpace.single 0 1))).1 1 ≤ 0 ∨
      (0 < ((isDefining_discFun n).val y).1 1 ∧ ∃ k : Fin n,
        ‖expand n (toPlane.symm ((isDefining_discFun n).val y).1) - k.val‖ ^ 2 < 3 / 800) ∧
      (valDeriv (isDefining_discFun n) y (bookFrame n y (EuclideanSpace.single 0 1))).2 1 < 0 := by
  have h1 := valDeriv_gradTurn_fst (isDefining_discFun n)
    (fun x => turnFun n (toPlane.symm ((isDefining_discFun n).val x).1)) y
  have h2 := valDeriv_gradTurn_snd (isDefining_discFun n)
    (fun x => turnFun n (toPlane.symm ((isDefining_discFun n).val x).1)) y
  have h3 := turnFun_sq_mul_le y
  by_cases hk : ∃ k : Fin n,
      ‖expand n (toPlane.symm ((isDefining_discFun n).val y).1) - k.val‖ ^ 2 < 3 / 800 ∧
        0 < ((isDefining_discFun n).val y).1 1
  · obtain ⟨k, hk, hp⟩ := hk
    refine Or.inr ⟨⟨hp, k, hk⟩, ?_⟩
    refine h2.trans_lt (mul_neg_of_pos_of_neg (turnFactor_pos _ _ _ y) ?_)
    rw [(halfGrad_discFun_of_sq_lt hk).2]
    have : (0 : ℝ) < n + 1 := by positivity
    nlinarith [mul_pos (mul_pos this this) hp]
  · left
    push Not at hk
    have hs : 0 ≤ turnFun n (toPlane.symm ((isDefining_discFun n).val y).1) := by
      by_cases hk' : ∀ k : Fin n,
          3 / 800 ≤ ‖expand n (toPlane.symm ((isDefining_discFun n).val y).1) - k.val‖ ^ 2
      · exact (turnFun_eq_zero hk').ge
      · push Not at hk'
        obtain ⟨k, hk'⟩ := hk'
        rw [turnFun_of_sq_lt hk', im_toPlane_symm]
        nlinarith [hk k hk']
    refine h1.trans_le ?_
    have h4 : 0 ≤ ((isDefining_discFun n).val y).2 1 * (1 -
        turnFun n (toPlane.symm ((isDefining_discFun n).val y).1) ^ 2 *
          (halfGrad (fun p => discFun n (toPlane.symm p)) ((isDefining_discFun n).val y).1 0 ^ 2 +
            ((isDefining_discFun n).val y).2 0 ^ 2)) := mul_nonneg hy.le (sub_nonneg.2 h3)
    have h5 : 0 ≤ ((isDefining_discFun n).val y).2 1 *
        (turnFun n (toPlane.symm ((isDefining_discFun n).val y).1) ^ 2 *
          halfGrad (fun p => discFun n (toPlane.symm p)) ((isDefining_discFun n).val y).1 1 ^ 2) :=
      mul_nonneg hy.le (by positivity)
    have h6 := mul_nonneg hs (add_nonneg (sq_nonneg (((isDefining_discFun n).val y).2 0)) (sq_nonneg
      (halfGrad (fun p => discFun n (toPlane.symm p)) ((isDefining_discFun n).val y).1 0)))
    linarith

/-- **On the middle surface** the first vector is the upward normal only at the base points of the
upper circles. -/
theorem exists_eq_slitCircle {y : (isDefining_discFun n).Carrier}
    (hy : height (isDefining_discFun n) y = 0) (hy1 : ((isDefining_discFun n).val y).1 1 < 1)
    {r : ℝ} (hr : 0 < r) (h : valDeriv (isDefining_discFun n) y
      (bookFrame n y (EuclideanSpace.single 0 1)) = (0, !₂[0, r])) :
    ∃ k : Fin n, y = slitCircle (-1) k 1 := by
  obtain ⟨hu, hp⟩ := val_of_isCombingZero_bookFrame hy (isCombingZero_of_valDeriv_eq hr.ne' h)
  have hB : 0 < halfGrad (fun p => discFun n (toPlane.symm p))
      ((isDefining_discFun n).val y).1 1 := by
    have h1 := valDeriv_gradTurn_snd (isDefining_discFun n)
      (fun x => turnFun n (toPlane.symm ((isDefining_discFun n).val x).1)) y
    refine pos_of_mul_pos_right (lt_of_lt_of_eq hr ?_)
      (turnFactor_pos (spunFrame (isDefining_discFun n)) (height (isDefining_discFun n))
        (fun x => turnFun n (toPlane.symm ((isDefining_discFun n).val x).1)) y).le
    rw [← h1]
    exact (congrArg (fun q : Ambient => q.2 1) h).symm
  have hf := (isDefining_discFun n).spinFun_val y
  rw [spinFun, hu, norm_zero, zero_pow two_ne_zero, add_zero] at hf
  rcases hp with hp | ⟨k, hp, hk⟩
  · have hfar : 3 / 20 < ‖toPlane.symm ((isDefining_discFun n).val y).1 - 4 / 5‖ := by
      refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, re_toPlane_symm, hp]
      norm_num
    rw [halfGrad_discFun_of_far hfar] at hB
    rw [discFun_of_far hfar.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_toPlane_symm,
      im_toPlane_symm, hp] at hf
    nlinarith
  · have h0 : (0 : ℝ) < n + 1 := by positivity
    have h1 : toPlane.symm ((isDefining_discFun n).val y).1 =
        ⟨holeCentre n k, ((isDefining_discFun n).val y).1 1⟩ :=
      Complex.ext ((re_toPlane_symm _).trans hp) (im_toPlane_symm _)
    have h2 : ‖expand n (toPlane.symm ((isDefining_discFun n).val y).1) - k.val‖ < 3 / 50 := by
      rw [h1, norm_expand_line, hk]
      field_simp
      norm_num
    rw [(halfGrad_discFun_of_hole h2).2] at hB
    have h3 : ((isDefining_discFun n).val y).1 1 < 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg (sq_nonneg (400 * ((n : ℝ) + 1))) hcon]
    rw [abs_of_neg h3] at hk
    refine ⟨k, (isDefining_discFun n).isEmbedding_val.injective ?_⟩
    rw [val_slitCircle, slitHeight_eq]
    refine Prod.ext (PiLp.ext fun i => ?_) (hu.trans (PiLp.ext fun i => ?_)) <;> fin_cases i
    · simpa [holeCentre] using hp
    · simp [holeRadius]
      rw [← neg_eq_iff_eq_neg, hk]
      field_simp
    · simp
    · simp

end FurtherProofs.KuperbergHennings

end
