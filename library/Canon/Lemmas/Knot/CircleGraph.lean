/-
Closed curves that are graphs over the unit circle, and the knots they give.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Graphs over the unit circle

For a height function `h`, the curve `t ↦ (cos t, sin t, h (cos t))` lies over the unit circle of
the plane `z = 0`.  It is a closed curve without double points, smooth with nowhere vanishing
velocity when `h` is smooth, so it gives a knot, and any two such knots are isotopic: all of them
are trivial.  They serve as explicit knots that coincide with the round circle exactly where the
height vanishes.

## Main definitions and results

* `Knot.CircleGraph.lifted h`: the curve `t ↦ (cos t, sin t, h (cos t))`.
* `Knot.CircleGraph.knot h hh`: the knot with this curve, for a smooth height `h`.
* `Knot.CircleGraph.isotopic_knot`: two such knots are isotopic.
* `Knot.CircleGraph.knot_zero`: the height zero gives `Knot.unknot`.
* `Knot.CircleGraph.leftHeight`, `Knot.CircleGraph.rightHeight`: smooth heights that vanish
  exactly for `x ≥ -1/2` and exactly for `x ≤ 1/2`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace CircleGraph

/-- The curve over the unit circle of the plane `z = 0` whose height over `(x, y)` is `h x`. -/
noncomputable def lifted (h : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin t, h (Real.cos t)]

/-- The first coordinate of a circle graph. -/
theorem lifted_zero (h : ℝ → ℝ) (t : ℝ) : lifted h t 0 = Real.cos t := rfl

/-- Two points of two circle graphs are equal exactly when their three coordinates are. -/
theorem lifted_eq_lifted_iff (h g : ℝ → ℝ) (s t : ℝ) :
    lifted h s = lifted g t ↔
      Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t ∧ h (Real.cos s) = g (Real.cos t) := by
  constructor
  · intro e
    exact ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e,
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e,
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e⟩
  · rintro ⟨e0, e1, e2⟩
    rw [e0] at e2
    simp only [lifted, e0, e1, e2]

/-- A point of a circle graph lies on the unit circle of the plane `z = 0` exactly when the
height vanishes there. -/
theorem lifted_eq_circle_iff (h : ℝ → ℝ) (t : ℝ) :
    lifted h t = !₂[Real.cos t, Real.sin t, 0] ↔ h (Real.cos t) = 0 := by
  constructor
  · intro e
    exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  · intro e
    simp only [lifted, e]

/-- The velocity of a circle graph. -/
theorem hasDerivAt_lifted {h : ℝ → ℝ} {h' t : ℝ} (hh : HasDerivAt h h' (Real.cos t)) :
    HasDerivAt (lifted h)
      (!₂[-Real.sin t, Real.cos t, h' * -Real.sin t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hh.comp t (Real.hasDerivAt_cos t)

/-- A circle graph with smooth height is a smooth curve. -/
theorem contDiff_lifted {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (lifted h) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact hh.comp Real.contDiff_cos

/-- A circle graph is periodic of period `2π`. -/
theorem periodic_lifted (h : ℝ → ℝ) : Function.Periodic (lifted h) (2 * Real.pi) := by
  intro t
  simp only [lifted, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a circle graph with differentiable height vanishes nowhere. -/
theorem deriv_lifted_ne_zero {h : ℝ → ℝ} (hh : Differentiable ℝ h) (t : ℝ) :
    deriv (lifted h) t ≠ 0 := by
  rw [(hasDerivAt_lifted (hh (Real.cos t)).hasDerivAt).deriv]
  intro h0
  have e0 : -Real.sin t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h0
  have e1 : Real.cos t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h0
  have := Real.sin_sq_add_cos_sq t
  rw [e1, neg_eq_zero.mp e0] at this
  norm_num at this

/-- A circle graph has no double points: two parameters with the same image differ by a multiple
of `2π`. -/
theorem lifted_injective {h : ℝ → ℝ} {s t : ℝ} (e : lifted h s = lifted h t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  exists_int_sub_eq_of_cos_eq_of_sin_eq ((lifted_eq_lifted_iff h h s t).1 e).1
    ((lifted_eq_lifted_iff h h s t).1 e).2.1

/-- The knot in `ℝ³` that is the graph of a smooth height function over the unit circle. -/
noncomputable def knot (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => lifted h) (fun _ => contDiff_lifted hh) (fun _ => periodic_lifted h)
    (fun _ => deriv_lifted_ne_zero (hh.differentiable (by simp)))
    (fun i j _ _ e => ⟨Subsingleton.elim i j, lifted_injective e⟩)

/-- The curve of the knot of a circle graph. -/
theorem knot_apply (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (i : Fin 1) (t : ℝ) :
    knot h hh i t = lifted h t := rfl

/-- The graph of the height zero is the standard unknot. -/
theorem knot_zero : knot (fun _ => 0) contDiff_const = unknot := by
  ext i t
  rfl

/-- Any two knots that are graphs over the unit circle are isotopic: the heights are joined by
a segment. -/
theorem isotopic_knot {h g : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) :
    (knot h hh).IsotopicB (knot g hg) := by
  have hfam : ∀ u : ℝ, ContDiff ℝ ∞ fun x => (1 - u) * h x + u * g x := fun u =>
    (contDiff_const.mul hh).add (contDiff_const.mul hg)
  refine Link.isotopic_of_curveFamily (knot h hh) (knot g hg)
    (fun u _ => lifted fun x => (1 - u) * h x + u * g x) ?_ ?_ ?_ ?_ ?_ ?_
  · intro _
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_cos.comp contDiff_snd
    · exact Real.contDiff_sin.comp contDiff_snd
    · exact ((contDiff_const.sub contDiff_fst).mul
        (hh.comp (Real.contDiff_cos.comp contDiff_snd))).add
        (contDiff_fst.mul (hg.comp (Real.contDiff_cos.comp contDiff_snd)))
  · intro u _ _
    exact periodic_lifted _
  · intro u _ _ t
    exact deriv_lifted_ne_zero ((hfam u).differentiable (by simp)) t
  · intro u _ i j s t e
    exact ⟨Subsingleton.elim i j, lifted_injective e⟩
  · intro i t
    rw [knot_apply]
    simp only [lifted]
    ring_nf
  · intro i t
    rw [knot_apply]
    simp only [lifted]
    ring_nf

/-- Every knot that is a graph over the unit circle is trivial. -/
theorem isotopic_unknot {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : (knot h hh).IsotopicB unknot := by
  rw [← knot_zero]
  exact isotopic_knot hh contDiff_const

/-- A smooth height that vanishes exactly for `x ≥ -1/2`: a bump over the left part of the
circle. -/
noncomputable def leftHeight (x : ℝ) : ℝ := expNegInvGlue (-x - 1 / 2)

/-- A smooth height that vanishes exactly for `x ≤ 1/2`: a bump over the right part of the
circle. -/
noncomputable def rightHeight (x : ℝ) : ℝ := expNegInvGlue (x - 1 / 2)

/-- The left height is smooth. -/
theorem contDiff_leftHeight : ContDiff ℝ ∞ leftHeight :=
  expNegInvGlue.contDiff.comp ((contDiff_id.neg).sub contDiff_const)

/-- The right height is smooth. -/
theorem contDiff_rightHeight : ContDiff ℝ ∞ rightHeight :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The left height vanishes for `x ≥ -1/2`. -/
theorem leftHeight_eq_zero {x : ℝ} (hx : -(1 / 2) ≤ x) : leftHeight x = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

/-- The left height is positive for `x < -1/2`. -/
theorem leftHeight_pos {x : ℝ} (hx : x < -(1 / 2)) : 0 < leftHeight x :=
  expNegInvGlue.pos_of_pos (by linarith)

/-- The right height vanishes for `x ≤ 1/2`. -/
theorem rightHeight_eq_zero {x : ℝ} (hx : x ≤ 1 / 2) : rightHeight x = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

/-- The right height is positive for `x > 1/2`. -/
theorem rightHeight_pos {x : ℝ} (hx : 1 / 2 < x) : 0 < rightHeight x :=
  expNegInvGlue.pos_of_pos (by linarith)

/-- The curve obtained from the unit circle of the plane `z = 0` by moving its point `(x, y, 0)` to
`(x + h x, y, 0)`. -/
noncomputable def pushed (h : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t + h (Real.cos t), Real.sin t, 0]

/-- The first coordinate of a pushed circle. -/
theorem pushed_zero (h : ℝ → ℝ) (t : ℝ) : pushed h t 0 = Real.cos t + h (Real.cos t) := rfl

/-- A pushed circle is at the point of the circle exactly where the push vanishes. -/
theorem pushed_eq_circle_iff (h : ℝ → ℝ) (t : ℝ) :
    pushed h t = !₂[Real.cos t, Real.sin t, 0] ↔ h (Real.cos t) = 0 := by
  constructor
  · intro e
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    simpa [pushed] using h0
  · intro e
    simp [pushed, e]

/-- A smooth push that vanishes for `x ≥ -1/2` and equals `2` at `x = -1`: it moves the left end
of the circle across the plane `x = 0`. -/
noncomputable def overPush (x : ℝ) : ℝ := 2 * Real.smoothTransition (-2 * x - 1)

/-- The push `overPush` vanishes for `x ≥ -1/2`. -/
theorem overPush_eq_zero {x : ℝ} (hx : -(1 / 2) ≤ x) : overPush x = 0 := by
  rw [overPush, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The push `overPush` equals `2` at `x = -1`. -/
theorem overPush_neg_one : overPush (-1) = 2 := by
  rw [overPush, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

end CircleGraph

end Knot
