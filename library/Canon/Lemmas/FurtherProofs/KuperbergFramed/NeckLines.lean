/-
Coordinates on the half of a neck in which its lines are vertical.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Neck
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The lines in the neck of a handle

In the upper half of the neck of a handle two functions are constant along the lines `neckLine 1`.
With any third function which is monotone along the lines they are coordinates.  A good third
function is one which vanishes on the middle disc and on the wall of the neck.

## Main definitions

* `neckCoord n`: the two functions, and the third function `n`.
* `neckHeight`: the third function which vanishes on the disc and on the wall.
* `halfNeck`: the upper half of the neck, up to the height one.
* `neckMirror`: the reflection which exchanges the halves.

## Main results

* `bijective_fderiv_neckCoord`: these are coordinates.
* `injOn_neckCoord`: on the half of the neck they are injective.
* `exists_neckHeight_eq`: every line runs to the disc or to the wall.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The first two coordinates, multiplied by this factor, are constant along the lines. -/
def neckFactor (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  3 - q 0 ^ 2 - q 1 ^ 2 - 3 * q 2 ^ 2 + 12 * q 2

/-- The two functions which are constant along the lines, and a third function. -/
def neckCoord (n : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 * neckFactor q, q 1 * neckFactor q, n q]

variable {n : EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}

/-- The derivative of a coordinate. -/
theorem hasFDerivAt_coord (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

/-- The factor is smooth. -/
theorem contDiff_neckFactor : ContDiff ℝ ∞ neckFactor := by
  unfold neckFactor
  fun_prop

/-- The three functions are as smooth as the third. -/
theorem contDiffAt_neckCoord {k : ℕ∞} (hn : ContDiffAt ℝ k n q) :
    ContDiffAt ℝ k (neckCoord n) q := by
  have := (contDiff_neckFactor.contDiffAt (x := q)).of_le
    (show (k : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast le_top)
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i <;> simp [neckCoord] <;> fun_prop

/-- The derivative of the factor. -/
theorem fderiv_neckFactor (w : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ neckFactor q w =
    -(2 * (q 0 * w 0 + q 1 * w 1)) + (12 - 6 * q 2) * w 2 := by
  have h := hasFDerivAt_coord q
  have h1 := ((((((h 0).pow 2).const_sub 3).sub ((h 1).pow 2)).sub (((h 2).pow 2).const_mul 3)).add
    ((h 2).const_mul 12)).fderiv
  have h2 : fderiv ℝ neckFactor q w = _ := congrArg (fun L => L w) h1
  rw [h2]
  simp
  ring

/-- The derivative of the three functions. -/
theorem fderiv_neckCoord (hn : DifferentiableAt ℝ n q) (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (neckCoord n) q w = !₂[w 0 * neckFactor q + q 0 * fderiv ℝ neckFactor q w,
      w 1 * neckFactor q + q 1 * fderiv ℝ neckFactor q w, fderiv ℝ n q w] := by
  have h := hasFDerivAt_coord q
  have hf : HasFDerivAt neckFactor _ q :=
    (contDiff_neckFactor.differentiable (by simp) q).hasFDerivAt
  have hd : DifferentiableAt ℝ (neckCoord n) q := by
    refine (differentiableAt_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [neckCoord]
    · exact ((h 0).mul hf).differentiableAt
    · exact ((h 1).mul hf).differentiableAt
    · exact hn
  have hc (i : Fin 3) : fderiv ℝ (neckCoord n) q w i = fderiv ℝ (fun q => neckCoord n q i) q w :=
    (congrArg (fun L => L w)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q
        hd.hasFDerivAt).fderiv).symm
  ext i
  rw [hc]
  fin_cases i
  · refine (congrArg (fun L => L w) ((h 0).mul hf).fderiv).trans ?_
    simp
    ring
  · refine (congrArg (fun L => L w) ((h 1).mul hf).fderiv).trans ?_
    simp
    ring
  · rfl

/-- The first two functions are constant along the lines. -/
theorem fderiv_neckCoord_neckLine (hn : DifferentiableAt ℝ n q) :
    fderiv ℝ (neckCoord n) q (neckLine 1 q) = !₂[0, 0, fderiv ℝ n q (neckLine 1 q)] := by
  rw [fderiv_neckCoord hn, fderiv_neckFactor]
  ext i
  fin_cases i
  · simp [neckLine, neckFactor]
    ring
  · simp [neckLine, neckFactor]
    ring
  · rfl

/-- A vector along which the first two functions are constant is a multiple of the line. -/
theorem smul_eq_smul_neckLine (hn : DifferentiableAt ℝ n q) (hf : neckFactor q ≠ 0)
    {w : EuclideanSpace ℝ (Fin 3)} (h0 : fderiv ℝ (neckCoord n) q w 0 = 0)
    (h1 : fderiv ℝ (neckCoord n) q w 1 = 0) : neckLine 1 q 2 • w = w 2 • neckLine 1 q := by
  rw [fderiv_neckCoord hn, fderiv_neckFactor] at h0 h1
  have h0 : w 0 * neckFactor q +
    q 0 * (-(2 * (q 0 * w 0 + q 1 * w 1)) + (12 - 6 * q 2) * w 2) = 0 := h0
  have h1 : w 1 * neckFactor q +
    q 1 * (-(2 * (q 0 * w 0 + q 1 * w 1)) + (12 - 6 * q 2) * w 2) = 0 := h1
  set f := neckFactor q with hfq
  have hV : 3 * neckLine 1 q 2 = f - 2 * (q 0 ^ 2 + q 1 ^ 2) := by
    simp [neckLine, hfq, neckFactor]
    ring
  set V := neckLine 1 q 2
  set β := -(2 * (q 0 * w 0 + q 1 * w 1)) + (12 - 6 * q 2) * w 2 with hβ
  have h2 : 3 * V * β = f * ((12 - 6 * q 2) * w 2) := by
    rw [hV]
    linear_combination (-2 * q 0) * h0 + (-2 * q 1) * h1 + f * hβ
  ext i
  fin_cases i
  · refine mul_left_cancel₀ hf ?_
    change f * (V * w 0) = f * (w 2 * ((2 * 1 * q 2 - 4) * q 0))
    linear_combination V * h0 - q 0 / 3 * h2
  · refine mul_left_cancel₀ hf ?_
    change f * (V * w 1) = f * (w 2 * ((2 * 1 * q 2 - 4) * q 1))
    linear_combination V * h1 - q 1 / 3 * h2
  · simp [V, mul_comm]

/-- **With a third function which is monotone along the lines the functions are coordinates.** -/
theorem bijective_fderiv_neckCoord (hn : DifferentiableAt ℝ n q) (hf : neckFactor q ≠ 0)
    (hV : neckLine 1 q 2 ≠ 0) (h : fderiv ℝ n q (neckLine 1 q) ≠ 0) :
    Function.Bijective (fderiv ℝ (neckCoord n) q) := by
  have hi : Function.Injective
      (fderiv ℝ (neckCoord n) q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hw : fderiv ℝ (neckCoord n) q w = 0 := hw
    have h1 := smul_eq_smul_neckLine hn hf (w := w) (by simp [hw]) (by simp [hw])
    have h2 : fderiv ℝ n q w = 0 := by
      have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (fderiv_neckCoord hn w)
      simpa [hw] using h3.symm
    have h3 := congrArg (fderiv ℝ n q) h1
    rw [map_smul, map_smul, h2, smul_zero, eq_comm, smul_eq_zero] at h3
    rw [h3.resolve_right h, zero_smul, smul_eq_zero] at h1
    exact h1.resolve_left hV
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- A function which increases along the lines and vanishes on the disc and on the wall. -/
def neckHeight (q : EuclideanSpace ℝ (Fin 3)) : ℝ := -(q 2 * neck q)

/-- The third function is smooth. -/
theorem contDiff_neckHeight : ContDiff ℝ ∞ neckHeight := by
  have := contDiff_neck
  unfold neckHeight
  fun_prop

/-- The last component of the line. -/
theorem neckLine_two (q : EuclideanSpace ℝ (Fin 3)) :
    neckLine 1 q 2 = 1 - q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + 4 * q 2 := by
  simp [neckLine]

/-- The factor and the last component of the line. -/
theorem neckFactor_eq (q : EuclideanSpace ℝ (Fin 3)) :
    neckFactor q = 3 * neckLine 1 q 2 + 2 * (q 0 ^ 2 + q 1 ^ 2) := by
  rw [neckLine_two, neckFactor]
  ring

/-- The derivative of the equation of the neck. -/
theorem fderiv_neck (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ neck q w = 2 * (q 0 * w 0 + q 1 * w 1) - 2 * q 2 * w 2 := by
  have h := hasFDerivAt_coord q
  have h2 : fderiv ℝ neck q w = _ := congrArg (fun L => L w)
    (((((h 0).pow 2).add ((h 1).pow 2)).sub_const 1).sub ((h 2).pow 2)).fderiv
  rw [h2]
  simp
  ring

/-- The derivative of the third function. -/
theorem fderiv_neckHeight (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ neckHeight q w = -(w 2 * neck q) - q 2 * fderiv ℝ neck q w := by
  have h := hasFDerivAt_coord q 2
  have h2 : fderiv ℝ neckHeight q w = _ := congrArg (fun L => L w)
    (h.mul ((contDiff_neck.differentiable (by simp) q).hasFDerivAt)).neg.fderiv
  rw [h2]
  simp
  ring

/-- The derivative of the equation of the neck along the lines. -/
theorem fderiv_neck_neckLine : fderiv ℝ neck q (neckLine 1 q) =
    -(4 * (2 - q 2) * (q 0 ^ 2 + q 1 ^ 2) + 2 * q 2 * neckLine 1 q 2) := by
  rw [fderiv_neck]
  simp [neckLine]
  ring

/-- The function `neck` decreases along the lines. -/
theorem fderiv_neck_neckLine_neg (h0 : 0 < q 2) (h1 : q 2 ≤ 1) (hV : 0 < neckLine 1 q 2) :
    fderiv ℝ neck q (neckLine 1 q) < 0 := by
  rw [fderiv_neck_neckLine, neg_lt_zero]
  have : 0 ≤ 2 - q 2 := by linarith
  positivity

/-- The derivative of a smooth step. -/
theorem fderiv_smoothTransition_comp {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : DifferentiableAt ℝ g q) (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun q => Real.smoothTransition (g q)) q w =
      deriv Real.smoothTransition (g q) * fderiv ℝ g q w :=
  congrArg (fun L => L w) (((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by simp) _).hasDerivAt.comp_hasFDerivAt q hg.hasFDerivAt).fderiv

/-- The function `neckCut` decreases along the lines. -/
theorem fderiv_neckCut_neckLine_neg (h0 : 0 < q 2) (h1 : q 2 ≤ 1) (hV : 0 < neckLine 1 q 2) :
    fderiv ℝ neckCut q (neckLine 1 q) < 0 := by
  have h := hasFDerivAt_coord q 2
  have h2 := ((h.pow 2).const_mul 8).const_sub 2
  have h3 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) =>
      Real.smoothTransition (2 - 8 * q 2 ^ 2)) q :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp q
      h2.differentiableAt
  have h4 : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => Real.smoothTransition (2 - 8 * q 2 ^ 2))
      q (neckLine 1 q) =
        deriv Real.smoothTransition (2 - 8 * q 2 ^ 2) * -(16 * q 2 * neckLine 1 q 2) := by
    rw [fderiv_smoothTransition_comp h2.differentiableAt, h2.fderiv]
    congr 1
    simp
    ring
  have h5 : fderiv ℝ neckCut q (neckLine 1 q) = fderiv ℝ neck q (neckLine 1 q) + 3 / 2 *
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => Real.smoothTransition (2 - 8 * q 2 ^ 2)) q
        (neckLine 1 q) := congrArg (fun L => L (neckLine 1 q))
      ((contDiff_neck.differentiable (by simp) q).hasFDerivAt.add
        (h3.hasFDerivAt.const_mul (3 / 2))).fderiv
  rw [h5, h4]
  have h6 := Real.smoothTransition.monotone.deriv_nonneg (x := 2 - 8 * q 2 ^ 2)
  nlinarith [fderiv_neck_neckLine_neg h0 h1 hV, mul_nonneg h6 (mul_pos h0 hV).le]

/-- The third function increases along the lines. -/
theorem fderiv_neckHeight_neckLine_pos (h0 : 0 ≤ q 2) (h1 : q 2 ≤ 1) (hV : 0 < neckLine 1 q 2)
    (hq : neck q < 0) : 0 < fderiv ℝ neckHeight q (neckLine 1 q) := by
  rw [fderiv_neckHeight]
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, sub_zero, neg_pos]
    exact mul_neg_of_pos_of_neg hV hq
  · have h2 := neg_pos.2 (fderiv_neck_neckLine_neg h0 h1 hV)
    nlinarith [mul_pos hV (neg_pos.2 hq), mul_pos h0 h2]

/-- The monotonicity of the two functions in the radius and in the height. -/
private theorem le_and_le {r w r' w' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hw' : 0 ≤ w') (hw1' : w' ≤ 1) (h : r ^ 2 ≤ 1 + w ^ 2) (h' : r' ^ 2 ≤ 1 + w' ^ 2)
    (hf : r * (3 - r ^ 2 - 3 * w ^ 2 + 12 * w) = r' * (3 - r' ^ 2 - 3 * w' ^ 2 + 12 * w'))
    (hu : w' * (1 + w' ^ 2 - r' ^ 2) ≤ w * (1 + w ^ 2 - r ^ 2)) : w' ≤ w ∧ r ≤ r' := by
  have key {r w r' w' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hw : 0 ≤ w) (hw' : w' ≤ 1)
      (h' : r' ^ 2 ≤ 1 + w' ^ 2) (hww : w ≤ w') (hrr : r ≤ r')
      (hf : r * (3 - r ^ 2 - 3 * w ^ 2 + 12 * w) = r' * (3 - r' ^ 2 - 3 * w' ^ 2 + 12 * w')) :
      r = r' ∧ r * (w' - w) = 0 := by
    have h1 : 0 ≤ r * (w' - w) * (12 - 3 * (w + w')) :=
      mul_nonneg (mul_nonneg hr (sub_nonneg.2 hww)) (by linarith)
    have h2 : 0 ≤ (r' - r) * (3 - (r ^ 2 + r * r' + r' ^ 2) - 3 * w' ^ 2 + 12 * w') := by
      refine mul_nonneg (sub_nonneg.2 hrr) ?_
      nlinarith
    have h3 : r * (w' - w) * (12 - 3 * (w + w')) +
      (r' - r) * (3 - (r ^ 2 + r * r' + r' ^ 2) - 3 * w' ^ 2 + 12 * w') = 0 := by linarith
    have h4 : r * (w' - w) = 0 := by
      have : r * (w' - w) * (12 - 3 * (w + w')) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    refine ⟨?_, h4⟩
    by_contra hne
    have hlt : r < r' := lt_of_le_of_ne hrr hne
    have h5 : 0 < 3 - (r ^ 2 + r * r' + r' ^ 2) - 3 * w' ^ 2 + 12 * w' := by
      nlinarith
    nlinarith [mul_pos (sub_pos.2 hlt) h5]
  have h1 : w' ≤ w := by
    by_contra! hlt
    rcases le_or_gt r r' with hrr | hrr
    · obtain ⟨rfl, h1⟩ := key hr hr' hw hw1' h' hlt.le hrr hf
      have h2 : r = 0 := (mul_eq_zero.1 h1).resolve_right (by linarith)
      subst h2
      nlinarith [sq_nonneg w, sq_nonneg w', pow_lt_pow_left₀ hlt hw three_ne_zero]
    · have h2 : r' ^ 2 < r ^ 2 := pow_lt_pow_left₀ hrr hr' two_ne_zero
      have h3 : 0 < (w' - w) * (1 - r' ^ 2 + w' ^ 2 + w * w' + w ^ 2) := by
        refine mul_pos (sub_pos.2 hlt) ?_
        nlinarith [mul_nonneg hw hw', sq_nonneg w']
      nlinarith [mul_nonneg hw (sub_nonneg.2 h2.le)]
  refine ⟨h1, ?_⟩
  by_contra! hlt
  obtain ⟨h2, -⟩ := key hr' hr hw' hw1 h h1 hlt.le hf.symm
  exact hlt.ne h2

/-- The upper half of the neck, up to the height one. -/
def halfNeck : Set (EuclideanSpace ℝ (Fin 3)) := {q | 0 ≤ q 2 ∧ q 2 ≤ 1 ∧ neck q ≤ 0}

/-- The half of the neck is compact. -/
theorem isCompact_halfNeck : IsCompact halfNeck := by
  have hc : IsClosed halfNeck := by
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
    exact (isClosed_le continuous_const h2).inter ((isClosed_le h2 continuous_const).inter
      (isClosed_le contDiff_neck.continuous continuous_const))
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset hc
    fun q ⟨h0, h1, h2⟩ => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [neck] at h2
  nlinarith

/-- On the half of the neck the factor is positive. -/
theorem neckFactor_pos (hq : q ∈ halfNeck) : 0 < neckFactor q := by
  obtain ⟨h0, h1, h2⟩ := hq
  rw [neck] at h2
  rw [neckFactor]
  nlinarith

/-- In the half of the neck the lines run upwards. -/
theorem neckLine_two_pos (h0 : 0 ≤ q 2) (h1 : q 2 ≤ 1) (hq : neck q < 0) :
    0 < neckLine 1 q 2 := by
  rw [neck] at hq
  rw [neckLine_two]
  nlinarith

/-- On one line the height and the distance from the axis are monotone. -/
theorem le_and_le_of_neckHeight_le {p : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ halfNeck)
    (hp : p ∈ halfNeck) (h0 : p 0 * neckFactor p = q 0 * neckFactor q)
    (h1 : p 1 * neckFactor p = q 1 * neckFactor q) (h : neckHeight p ≤ neckHeight q) :
    p 2 ≤ q 2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
  have hr (q : EuclideanSpace ℝ (Fin 3)) : √(q 0 ^ 2 + q 1 ^ 2) ^ 2 = q 0 ^ 2 + q 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ halfNeck) :
      √(q 0 ^ 2 + q 1 ^ 2) * neckFactor q =
        √((q 0 * neckFactor q) ^ 2 + (q 1 * neckFactor q) ^ 2) := by
    rw [mul_pow, mul_pow, ← add_mul, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (neckFactor_pos hq).le]
  have h2 := le_and_le (Real.sqrt_nonneg (q 0 ^ 2 + q 1 ^ 2)) (Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2))
    hq.1 hq.2.1 hp.1 hp.2.1 (by have := hq.2.2; rw [neck] at this; rw [hr]; linarith)
    (by have := hp.2.2; rw [neck] at this; rw [hr]; linarith) (by
      have h3 := (hs hp).symm
      rw [h0, h1, ← hs hq] at h3
      rw [hr, hr]
      simp only [neckFactor] at h3
      linarith) (by
      rw [hr, hr]
      simp only [neckHeight, neck] at h
      linarith)
  refine ⟨h2.1, ?_⟩
  rw [← hr, ← hr p]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2.2 2

/-- **On the half of the neck the coordinates are injective.** -/
theorem injOn_neckCoord : InjOn (neckCoord neckHeight) halfNeck := fun p hp q hq h => by
  have hi (i : Fin 3) := congrFun (congrArg WithLp.ofLp h) i
  have h0 : p 0 * neckFactor p = q 0 * neckFactor q := hi 0
  have h1 : p 1 * neckFactor p = q 1 * neckFactor q := hi 1
  have h2 : neckHeight p = neckHeight q := hi 2
  have h3 := le_and_le_of_neckHeight_le hq hp h0 h1 h2.le
  have h4 := le_and_le_of_neckHeight_le hp hq h0.symm h1.symm h2.ge
  have h5 : p 2 = q 2 := h3.1.antisymm h4.1
  have h6 : neckFactor p = neckFactor q := by
    rw [neckFactor, neckFactor, h5]
    linarith
  have h7 := (neckFactor_pos hq).ne'
  rw [h6] at h0 h1
  ext i
  fin_cases i
  · exact mul_right_cancel₀ h7 h0
  · exact mul_right_cancel₀ h7 h1
  · exact h5

/-- The coordinates are smooth. -/
theorem contDiffAt_neckCoord_neckHeight : ContDiffAt ℝ ∞ (neckCoord neckHeight) q :=
  contDiffAt_neckCoord contDiff_neckHeight.contDiffAt

/-- Off the wall the coordinates are regular. -/
theorem bijective_fderiv_neckCoord_neckHeight (h0 : 0 ≤ q 2) (h1 : q 2 ≤ 1) (hq : neck q < 0) :
    Function.Bijective (fderiv ℝ (neckCoord neckHeight) q) := by
  have hV := neckLine_two_pos h0 h1 hq
  exact bijective_fderiv_neckCoord (contDiff_neckHeight.differentiable (by simp) q)
    (neckFactor_pos ⟨h0, h1, hq.le⟩).ne' hV.ne' (fderiv_neckHeight_neckLine_pos h0 h1 hV hq).ne'

/-- Off the wall the coordinates are open. -/
theorem map_nhds_neckCoord (h0 : 0 ≤ q 2) (h1 : q 2 ≤ 1) (hq : neck q < 0) :
    map (neckCoord neckHeight) (𝓝 q) = 𝓝 (neckCoord neckHeight q) :=
  (contDiffAt_neckCoord_neckHeight.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 (bijective_fderiv_neckCoord_neckHeight h0 h1 hq).2)

/-- **Every line runs to the disc or to the wall.** -/
theorem exists_neckHeight_eq (hq : q ∈ halfNeck) (hq1 : q 2 < 1) {v : ℝ}
    (hv : v ∈ Icc 0 (neckHeight q)) : ∃ p ∈ halfNeck,
      neckCoord neckHeight p = !₂[q 0 * neckFactor q, q 1 * neckFactor q, v] := by
  have hN : Continuous (neckCoord neckHeight) := continuous_iff_continuousAt.2 fun p =>
    (contDiffAt_neckCoord (k := 0) (contDiff_neckHeight.contDiffAt.of_le (by simp))).continuousAt
  set A : Set (EuclideanSpace ℝ (Fin 3)) := halfNeck ∩ neckCoord neckHeight ⁻¹'
    {x | x 0 = q 0 * neckFactor q ∧ x 1 = q 1 * neckFactor q ∧ v ≤ x 2}
  have hA : IsCompact A := by
    refine isCompact_halfNeck.inter_right (IsClosed.preimage hN ?_)
    have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := by fun_prop
    exact (isClosed_eq (h 0) continuous_const).inter ((isClosed_eq (h 1) continuous_const).inter
      (isClosed_le continuous_const (h 2)))
  obtain ⟨p, ⟨hp, h0, h1, h2⟩, hmin⟩ := hA.exists_isMinOn ⟨q, hq, rfl, rfl, hv.2⟩
    contDiff_neckHeight.continuous.continuousOn
  have hvp : neckHeight p = v := by
    by_contra hne
    have hlt : v < neckHeight p := lt_of_le_of_ne h2 (Ne.symm hne)
    have h3 := le_and_le_of_neckHeight_le hq hp h0 h1 (hmin ⟨hq, rfl, rfl, hv.2⟩)
    have h4 : 0 < p 2 * -neck p := by
      have := hv.1.trans_lt hlt
      rw [neckHeight] at this
      linarith
    have h5 : 0 < p 2 := (pos_of_mul_pos_left h4 (neg_nonneg.2 hp.2.2))
    have h6 : neck p < 0 := neg_pos.1 (pos_of_mul_pos_right h4 hp.1)
    have h7 : {x : EuclideanSpace ℝ (Fin 3) | 0 < x 2 ∧ x 2 < 1 ∧ neck x < 0} ∈ 𝓝 p := by
      have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := by fun_prop
      exact inter_mem ((isOpen_lt continuous_const (h 2)).mem_nhds h5) (inter_mem
        ((isOpen_lt (h 2) continuous_const).mem_nhds (h3.1.trans_lt hq1))
        ((isOpen_lt contDiff_neck.continuous continuous_const).mem_nhds h6))
    have h8 : Tendsto (fun t => !₂[q 0 * neckFactor q, q 1 * neckFactor q, t])
        (𝓝[<] neckHeight p) (𝓝 (neckCoord neckHeight p)) := by
      have h : Continuous fun t : ℝ => !₂[q 0 * neckFactor q, q 1 * neckFactor q, t] := by fun_prop
      convert (h.tendsto (neckHeight p)).mono_left nhdsWithin_le_nhds using 2
      ext i
      fin_cases i
      exacts [h0, h1, rfl]
    obtain ⟨t, ⟨hvt, htp⟩, x, ⟨hx0, hx1, hx⟩, hxt⟩ := Filter.nonempty_of_mem (inter_mem
      (Ioo_mem_nhdsLT hlt) (h8 (map_nhds_neckCoord h5.le hp.2.1 h6 ▸ image_mem_map h7)))
    have h9 (i : Fin 3) : neckCoord neckHeight x i = _ := congrFun (congrArg WithLp.ofLp hxt) i
    exact htp.not_ge ((hmin ⟨⟨hx0.le, hx1.le, hx.le⟩, h9 0, h9 1,
      hvt.le.trans_eq (h9 2).symm⟩).trans_eq (h9 2))
  refine ⟨p, hp, ?_⟩
  ext i
  fin_cases i
  exacts [h0, h1, hvp]

/-- Where its derivative is bijective a smooth map has a smooth local inverse. -/
theorem exists_localInverse {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ ∞ f q) (hb : Function.Bijective (fderiv ℝ f q)) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ ∞ g (f q) ∧
      (∀ᶠ x in 𝓝 q, g (f x) = x) ∧ ∀ᶠ y in 𝓝 (f q), f (g y) = y := by
  set L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f q) (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2)
  have hL : HasFDerivAt f (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) q :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have h := hf.hasStrictFDerivAt' hL (by simp)
  exact ⟨_, hf.to_localInverse hL (by simp), h.eventually_left_inverse, h.eventually_right_inverse⟩

/-- The map which multiplies the coordinates by given numbers. -/
def scaleMap (d : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => d i * v i
      map_add' := fun v w => by
        ext i
        simp [mul_add]
      map_smul' := fun c v => by
        ext i
        simp [mul_left_comm] }

/-- The coordinates of the image. -/
theorem scaleMap_apply (d : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    scaleMap d v i = d i * v i := rfl

/-- The reflection which exchanges the halves of the neck if `ε = -1`. -/
def neckMirror (ε : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  scaleMap ![1, 1, ε]

variable {ε : ℝ}

/-- The reflection is its own inverse. -/
theorem neckMirror_neckMirror (hε : ε = 1 ∨ ε = -1) (q : EuclideanSpace ℝ (Fin 3)) :
    neckMirror ε (neckMirror ε q) = q := by
  ext i
  rcases hε with rfl | rfl <;> fin_cases i <;> simp [neckMirror, scaleMap_apply]

/-- The reflection keeps the neck. -/
theorem neck_neckMirror (hε : ε = 1 ∨ ε = -1) (q : EuclideanSpace ℝ (Fin 3)) :
    neck (neckMirror ε q) = neck q := by
  rcases hε with rfl | rfl <;> simp [neckMirror, scaleMap_apply, neck]

/-- The reflection keeps the two ends of the neck. -/
theorem neckCut_neckMirror (hε : ε = 1 ∨ ε = -1) (q : EuclideanSpace ℝ (Fin 3)) :
    neckCut (neckMirror ε q) = neckCut q := by
  rcases hε with rfl | rfl <;> simp [neckMirror, scaleMap_apply, neckCut, neck]

/-- The reflection exchanges the lines of the two halves. -/
theorem neckLine_neckMirror (hε : ε = 1 ∨ ε = -1) (q : EuclideanSpace ℝ (Fin 3)) :
    neckLine 1 (neckMirror ε q) = neckMirror ε (neckLine ε q) := by
  ext i
  rcases hε with rfl | rfl <;> fin_cases i <;> simp [neckMirror, scaleMap_apply, neckLine]
  ring

end FurtherProofs.KuperbergFramed
