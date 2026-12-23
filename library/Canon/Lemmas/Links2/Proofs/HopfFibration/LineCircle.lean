/-
The great circles of the 3-sphere that lie in complex lines.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingCircle
import Canon.Published2.HopfFibration

/-!
# Great circles in complex lines and the Hopf fibration

The proofs use the great circle of the points `(z, w)` of the unit sphere of `ℂ²` with `z = A w`, as
a parametrised knot, `FloerLinks.Greene.lineCircle A`.  It is the official fibre of the Hopf
fibration through the point proportional to `(A, 1)`, with the same parameter.

## Main results

* `Published2.Links.HopfFibration.lineCircle_eq_fibre`: each of these great circles is a fibre.
* `Published2.Links.HopfFibration.fibre_eq_lineCircle_iff`: the fibres that are equal to one of
  them.
-/

open FloerLinks.Greene

namespace Published2.Links.HopfFibration

/-- The points of the great circle. -/
theorem linePoint_zero (A : ℂ) (t : ℝ) : linePoint A (t, 0) = (√(A.re ^ 2 + A.im ^ 2 + 1))⁻¹ •
    !₂[A.re * Real.cos t - A.im * Real.sin t, A.re * Real.sin t + A.im * Real.cos t,
      Real.cos t, Real.sin t] := by
  have hn : (lineVec A (t, 0)).1 ^ 2 + (lineVec A (t, 0)).2 ^ 2 = A.re ^ 2 + A.im ^ 2 := by
    simp [lineVec, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination (A.re ^ 2 + A.im ^ 2) * Real.sin_sq_add_cos_sq t
  rw [linePoint, windingPoint, Manifold3.TunnelOne.doubledPoint, hn]
  congr 1
  ext i
  fin_cases i <;> simp [Manifold3.TunnelOne.doubledVec, lineVec, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_div_cancel₀]

/-- **The great circles `z = A w` are fibres of the Hopf fibration**, for every complex number
`A`. -/
theorem lineCircle_eq_fibre (A : ℂ) :
    lineCircle A = HopfFibration.fibre (lineCircle A 0 0) := by
  refine Knot.Link.ext fun i t => Subtype.ext ?_
  have h : (HopfFibration.fibre (lineCircle A 0 0) i t).1 = Real.cos t • linePoint A (0, 0) +
      Real.sin t • !₂[-linePoint A (0, 0) 1, linePoint A (0, 0) 0, -linePoint A (0, 0) 3,
        linePoint A (0, 0) 2] := rfl
  refine Eq.trans ?_ h.symm
  show linePoint A (t, 0) = _
  rw [linePoint_zero, linePoint_zero]
  ext i
  fin_cases i <;> simp <;> ring

/-- The fibre through a point is the great circle `z = A w`, with the same parameter, exactly if the
point is the positive multiple of `(A, 1)` on the sphere. -/
theorem fibre_eq_lineCircle_iff {A : ℂ} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    HopfFibration.fibre x = lineCircle A ↔
      x.1 = (√(A.re ^ 2 + A.im ^ 2 + 1))⁻¹ • !₂[A.re, A.im, 1, 0] := by
  have h0 : (lineCircle A 0 0).1 = (√(A.re ^ 2 + A.im ^ 2 + 1))⁻¹ • !₂[A.re, A.im, 1, 0] :=
    (linePoint_zero A 0).trans (by simp)
  have hx : (HopfFibration.fibre x 0 0).1 = Real.cos 0 • x.1 +
      Real.sin 0 • !₂[-x.1 1, x.1 0, -x.1 3, x.1 2] := rfl
  rw [← h0]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, hx]
    simp
  · rw [lineCircle_eq_fibre, Subtype.ext h]

end Published2.Links.HopfFibration
