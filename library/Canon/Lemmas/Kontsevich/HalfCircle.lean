/-
The round circle of radius `1/2` in the plane `y = 0`, as a parametrized knot.
-/
import Canon.Topology.Knot.Isotopy

/-!
# A round circle in the plane `y = 0`

`ParametrizedKnot.halfCircle` is the circle `z ↦ (re z / 2, 0, im z / 2)`.  On it the height (the
third coordinate) has one maximum and one minimum, against two of each on the hump
`ParametrizedKnot.hump`; it is the unknot with which the hump must not be confused when maxima are
counted.
-/

open scoped ContDiff

noncomputable section

namespace ParametrizedKnot

/-- The round circle `z ↦ (re z / 2, 0, im z / 2)` of radius `1/2` in the plane `y = 0`. -/
def halfCircle : ParametrizedKnot where
  toFun z := !₂[(z : ℂ).re / 2, 0, (z : ℂ).im / 2]
  injective' z w h := by
    have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      at h0 h2
    exact Circle.ext (Complex.ext (by linarith) (by linarith))
  contDiff' := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  deriv_ne_zero' t := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hd : HasDerivAt (fun t => ![Real.cos t / 2, 0, Real.sin t / 2])
        ![-Real.sin t / 2, 0, Real.cos t / 2] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [(Real.hasDerivAt_cos t).div_const 2, hasDerivAt_const t (0 : ℝ),
          (Real.hasDerivAt_sin t).div_const 2]
    have hd' : HasDerivAt (fun t => !₂[Real.cos t / 2, 0, Real.sin t / 2])
        !₂[-Real.sin t / 2, 0, Real.cos t / 2] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h; have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2
    nlinarith [Real.sin_sq_add_cos_sq t]

end ParametrizedKnot
