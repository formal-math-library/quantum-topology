import Canon.Knot.Basic
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A circle with waves

An example of a knot in `ℝ³` that is cut by a horizontal plane in two points: a circle in a vertical
plane, with waves of a given size above the plane and waves of another size below it. The parts
above and below can be changed independently.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.WaveKnot

/-- The height of a circle with waves of the size `c` above the plane and of the size `d` below. -/
def waveHeight (c d : NNReal) (s : ℝ) : ℝ :=
  Real.sin s + Real.cos s ^ 2 * (c * expNegInvGlue (Real.sin s) - d * expNegInvGlue (-Real.sin s))

/-- The glueing function is flat on the left of `0`. -/
theorem deriv_glue {x : ℝ} (hx : x ≤ 0) : deriv expNegInvGlue x = 0 :=
  IsLocalMin.deriv_eq_zero <| .of_forall fun y => by
    rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.nonneg y

/-- The slope of the waves. -/
theorem hasDerivAt_waveHeight (c d : NNReal) (s : ℝ) : HasDerivAt (waveHeight c d)
    (Real.cos s + (2 * Real.cos s * -Real.sin s *
      (c * expNegInvGlue (Real.sin s) - d * expNegInvGlue (-Real.sin s)) + Real.cos s ^ 2 *
      (c * (deriv expNegInvGlue (Real.sin s) * Real.cos s) -
        d * (deriv expNegInvGlue (-Real.sin s) * -Real.cos s)))) s := by
  have g (x : ℝ) : HasDerivAt expNegInvGlue (deriv expNegInvGlue x) x :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have h1 := (Real.hasDerivAt_cos s).pow 2
  have h2 := ((g (Real.sin s)).comp s (Real.hasDerivAt_sin s)).const_mul (c : ℝ)
  have h3 := ((g (-Real.sin s)).comp s (Real.hasDerivAt_sin s).neg).const_mul (d : ℝ)
  refine ((Real.hasDerivAt_sin s).add (h1.mul (h2.sub h3))).congr_deriv ?_
  simp

/-- Where there are no waves the slope is that of the circle. -/
theorem deriv_waveHeight {c d : NNReal} {s : ℝ} (hc : c = 0 ∨ Real.sin s ≤ 0)
    (hd : d = 0 ∨ 0 ≤ Real.sin s) : deriv (waveHeight c d) s = Real.cos s := by
  have h1 : c * expNegInvGlue (Real.sin s) = 0 ∧ c * deriv expNegInvGlue (Real.sin s) = 0 := by
    rcases hc with rfl | hc
    · simp
    · simp [expNegInvGlue.zero_of_nonpos hc, deriv_glue hc]
  have h2 : d * expNegInvGlue (-Real.sin s) = 0 ∧ d * deriv expNegInvGlue (-Real.sin s) = 0 := by
    rcases hd with rfl | hd
    · simp
    · simp [expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hd), deriv_glue (neg_nonpos.2 hd)]
  rw [(hasDerivAt_waveHeight c d s).deriv, ← mul_assoc (c : ℝ), ← mul_assoc (d : ℝ), h1.1, h1.2,
    h2.1, h2.2]
  ring

/-- Above the plane the waves below do not matter. -/
theorem waveHeight_of_nonneg {c d : NNReal} {s : ℝ} (hs : 0 ≤ Real.sin s) :
    waveHeight c d s = Real.sin s + Real.cos s ^ 2 * (c * expNegInvGlue (Real.sin s)) := by
  rw [waveHeight, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hs), mul_zero, sub_zero]

/-- Below the plane the waves above do not matter. -/
theorem waveHeight_of_nonpos {c d : NNReal} {s : ℝ} (hs : Real.sin s ≤ 0) :
    waveHeight c d s = Real.sin s - Real.cos s ^ 2 * (d * expNegInvGlue (-Real.sin s)) := by
  rw [waveHeight, expNegInvGlue.zero_of_nonpos hs, mul_zero, zero_sub, mul_neg, sub_eq_add_neg]

/-- The upper half of the curve is above the plane. -/
theorem waveHeight_pos {c d : NNReal} {s : ℝ} (hs : 0 < Real.sin s) :
    0 < waveHeight c d s := by
  rw [waveHeight_of_nonneg hs.le]
  have := mul_nonneg (sq_nonneg (Real.cos s)) (mul_nonneg c.2 (expNegInvGlue.nonneg (Real.sin s)))
  exact add_pos_of_pos_of_nonneg hs this

/-- The lower half of the curve is below the plane. -/
theorem waveHeight_neg {c d : NNReal} {s : ℝ} (hs : Real.sin s < 0) :
    waveHeight c d s < 0 := by
  rw [waveHeight_of_nonpos hs.le]
  have := mul_nonneg (sq_nonneg (Real.cos s)) (mul_nonneg d.2 (expNegInvGlue.nonneg (-Real.sin s)))
  exact sub_neg_of_lt (hs.trans_le this)

/-- A circle in a vertical plane with waves of the size `c` above the horizontal plane through its
centre, and waves of the size `d` below. -/
def wave (c d : NNReal) : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ s => !₂[Real.cos s, 0, waveHeight c d s])
    (fun _ => by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact Real.contDiff_cos
      · exact contDiff_const
      · exact Real.contDiff_sin.add ((Real.contDiff_cos.pow 2).mul
          ((contDiff_const.mul (expNegInvGlue.contDiff.comp Real.contDiff_sin)).sub
            (contDiff_const.mul (expNegInvGlue.contDiff.comp Real.contDiff_sin.neg)))))
    (fun _ s => by simp [waveHeight])
    (fun _ s e => by
      have h1 : HasDerivAt (fun s => (!₂[Real.cos s, 0, waveHeight c d s] : EuclideanSpace ℝ (Fin 3)))
          !₂[-Real.sin s, 0, deriv (waveHeight c d) s] s := by
        rw [Knot.hasDerivAt_euclidean_iff]
        intro i
        fin_cases i
        · exact Real.hasDerivAt_cos s
        · exact hasDerivAt_const s (0 : ℝ)
        · exact (hasDerivAt_waveHeight c d s).differentiableAt.hasDerivAt
      rw [h1.deriv] at e
      have h0 : Real.sin s = 0 := neg_eq_zero.1 (congrFun (congrArg WithLp.ofLp e) 0)
      have h2 : deriv (waveHeight c d) s = 0 := congrFun (congrArg WithLp.ofLp e) 2
      rw [deriv_waveHeight (.inr h0.le) (.inr h0.ge)] at h2
      simpa [h0, h2] using Real.sin_sq_add_cos_sq s)
    (fun i j s t e => by
      have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp e) 0
      have h2 : waveHeight c d s = waveHeight c d t := congrFun (congrArg WithLp.ofLp e) 2
      refine ⟨Subsingleton.elim i j, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 ?_⟩
      have h3 : Real.sin s ^ 2 = Real.sin t ^ 2 := by
        rw [Real.sin_sq, Real.sin_sq, h0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exact h4
      · rcases lt_trichotomy (Real.sin t) 0 with h5 | h5 | h5
        · exact absurd h2 ((waveHeight_neg h5).trans (waveHeight_pos (by linarith))).ne'
        · rw [h4, h5, neg_zero]
        · exact absurd h2 ((waveHeight_neg (by linarith)).trans (waveHeight_pos h5)).ne)

end Published2.Links.WaveKnot

end
