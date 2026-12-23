/-
A knot in space over the plane figure-eight curve.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SegmentIsotopy

/-!
# The kinked unknot

For a real number `c`, the knot `t ↦ (sin t, sin t * cos t, cos t + c)` in `ℝ³` lies over the plane
figure-eight curve `t ↦ (sin t, sin t * cos t)`: its two points over the origin are the points of
parameters `0` and `π`, at the heights `1 + c` and `-1 + c`.  It is isotopic to the unknot.

The file does not use plane diagrams, so that it can serve in tests of every notion built on them.

## Main definitions and results

* `Knot.kinkKnot c`: the knot, with its coordinates `Knot.kinkKnot_apply_zero`, `_one`, `_two`.
* `Knot.kinkKnot_isotopic_unknot`: it is isotopic to the unknot.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The kinked unknot at the height `c` as a curve: `t ↦ (sin t, sin t * cos t, cos t + c)`. -/
def kinkKnotCurve (c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.sin t * Real.cos t, Real.cos t + c]

/-- The kinked unknot is a smooth curve. -/
theorem contDiff_kinkKnotCurve (c : ℝ) : ContDiff ℝ ∞ (kinkKnotCurve c) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_sin.mul Real.contDiff_cos
  · exact Real.contDiff_cos.add contDiff_const

/-- The kinked unknot has period `2π`. -/
theorem periodic_kinkKnotCurve (c : ℝ) : Function.Periodic (kinkKnotCurve c) (2 * Real.pi) := by
  intro t
  simp only [kinkKnotCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the kinked unknot at `t` is `(cos t, cos t ^ 2 - sin t ^ 2, -sin t)`. -/
theorem hasDerivAt_kinkKnotCurve (c t : ℝ) : HasDerivAt (kinkKnotCurve c)
    (!₂[Real.cos t, Real.cos t * Real.cos t - Real.sin t * Real.sin t, -Real.sin t] :
      EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · have h := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
    have e : Real.cos t * Real.cos t + Real.sin t * -Real.sin t =
        Real.cos t * Real.cos t - Real.sin t * Real.sin t := by ring
    rw [e] at h
    exact h
  · exact (Real.hasDerivAt_cos t).add_const c

/-- The velocity of the kinked unknot vanishes nowhere. -/
theorem deriv_kinkKnotCurve_ne_zero (c t : ℝ) : deriv (kinkKnotCurve c) t ≠ 0 := by
  rw [(hasDerivAt_kinkKnotCurve c t).deriv]
  intro h
  have h0 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 2
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The kinked unknot is injective modulo its period. -/
theorem kinkKnotCurve_injective {c s t : ℝ} (h : kinkKnotCurve c s = kinkKnotCurve c t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.cos s + c = Real.cos t + c := congrFun (congrArg WithLp.ofLp h) 2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (add_right_cancel h2) h0

/-- The kinked unknot at the height `c`: the parametrized knot
`t ↦ (sin t, sin t * cos t, cos t + c)` in `ℝ³`. -/
def kinkKnot (c : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => kinkKnotCurve c) (fun _ => contDiff_kinkKnotCurve c)
    (fun _ => periodic_kinkKnotCurve c) (fun _ => deriv_kinkKnotCurve_ne_zero c)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, kinkKnotCurve_injective h⟩)

/-- The points of the kinked unknot. -/
theorem kinkKnot_apply (c : ℝ) (i : Fin 1) (t : ℝ) : kinkKnot c i t = kinkKnotCurve c t := rfl

/-- The first coordinate of the kinked unknot. -/
theorem kinkKnot_apply_zero (c : ℝ) (i : Fin 1) (t : ℝ) : kinkKnot c i t 0 = Real.sin t := rfl

/-- The second coordinate of the kinked unknot. -/
theorem kinkKnot_apply_one (c : ℝ) (i : Fin 1) (t : ℝ) :
    kinkKnot c i t 1 = Real.sin t * Real.cos t := rfl

/-- The height of the kinked unknot. -/
theorem kinkKnot_apply_two (c : ℝ) (i : Fin 1) (t : ℝ) : kinkKnot c i t 2 = Real.cos t + c := rfl

/-- The unknot run from the point `(0, -1, 0)`: the curve `t ↦ (sin t, -cos t, 0)`, which is the
unknot with its parameter shifted by a quarter turn. -/
def shiftedCircle : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  unknot.reparam (fun _ t => t + -(Real.pi / 2)) (fun _ => contDiff_id.add contDiff_const)
    (fun _ t => by
      have hd : HasDerivAt (fun t : ℝ => t + -(Real.pi / 2)) 1 t :=
        (hasDerivAt_id t).add_const _
      rw [hd.deriv]
      exact one_pos)
    (fun _ t => by ring)

/-- The points of the shifted circle. -/
theorem shiftedCircle_apply (i : Fin 1) (t : ℝ) :
    shiftedCircle i t = !₂[Real.sin t, -Real.cos t, 0] := by
  show unknotCurve (t + -(Real.pi / 2)) = _
  unfold unknotCurve
  rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]

/-- The shifted circle is isotopic to the unknot. -/
theorem unknot_isotopic_shiftedCircle : unknot.IsotopicB shiftedCircle :=
  Link.isotopic_shift (fun _ => -(Real.pi / 2)) fun _ _ => rfl

/-- The velocity of the shifted circle. -/
theorem hasDerivAt_shiftedCircle (i : Fin 1) (t : ℝ) : HasDerivAt (shiftedCircle i)
    (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  have hfun : shiftedCircle i = fun t => (!₂[Real.sin t, -Real.cos t, 0] :
      EuclideanSpace ℝ (Fin 3)) := funext fun t => shiftedCircle_apply i t
  rw [hfun, hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact Real.hasDerivAt_sin t
  · have h := (Real.hasDerivAt_cos t).neg
    rw [neg_neg] at h
    exact h
  · exact hasDerivAt_const t (0 : ℝ)

/-- **The kinked unknot is isotopic to the unknot**: every point of the segment from the kinked
unknot to the shifted circle is a knot. -/
theorem kinkKnot_isotopic_unknot (c : ℝ) : (kinkKnot c).IsotopicB unknot := by
  refine Link.IsotopicB.trans ?_ unknot_isotopic_shiftedCircle.symm
  refine Link.isotopic_of_segment (kinkKnot c) shiftedCircle ?_ ?_
  · intro a ha i t h
    have hc : deriv (kinkKnot c i) t =
        !₂[Real.cos t, Real.cos t * Real.cos t - Real.sin t * Real.sin t, -Real.sin t] :=
      (hasDerivAt_kinkKnotCurve c t).deriv
    rw [hc, (hasDerivAt_shiftedCircle i t).deriv] at h
    have h0 : (1 - a) * Real.cos t + a * Real.cos t = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 - a) * (Real.cos t * Real.cos t - Real.sin t * Real.sin t) +
        a * Real.sin t = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (1 - a) * -Real.sin t + a * 0 = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 2
    have hcos : Real.cos t = 0 := by linarith
    have hsin : Real.sin t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have hsin0 : Real.sin t ≠ 0 := by
      intro h'
      rw [h'] at hsin
      norm_num at hsin
    have ha1 : 1 - a = 0 := by
      have : (1 - a) * Real.sin t = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hsin0
    rw [ha1, hcos] at h1
    have : a * Real.sin t = 0 := by linarith
    have ha0 : a = 0 := (mul_eq_zero.1 this).resolve_right hsin0
    linarith
  · intro a ha i j s t h
    refine ⟨Subsingleton.elim i j, ?_⟩
    rw [kinkKnot_apply, kinkKnot_apply, shiftedCircle_apply, shiftedCircle_apply] at h
    have h0 : (1 - a) * Real.sin s + a * Real.sin s = (1 - a) * Real.sin t + a * Real.sin t := by
      simpa [kinkKnotCurve] using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 - a) * (Real.sin s * Real.cos s) + a * -Real.cos s =
        (1 - a) * (Real.sin t * Real.cos t) + a * -Real.cos t := by
      simpa [kinkKnotCurve] using congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (1 - a) * (Real.cos s + c) + a * 0 = (1 - a) * (Real.cos t + c) + a * 0 := by
      simpa [kinkKnotCurve] using congrFun (congrArg WithLp.ofLp h) 2
    have hsin : Real.sin s = Real.sin t := by linarith
    have hcos : Real.cos s = Real.cos t := by
      by_cases ha1 : 1 - a = 0
      · have ha' : a = 1 := le_antisymm (sub_nonneg.1 ha1.ge) (sub_nonpos.1 ha1.le)
        rw [ha1, ha'] at h1
        linarith
      · have : (1 - a) * (Real.cos s - Real.cos t) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left ha1
        exact sub_eq_zero.1 this
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin

end Knot
