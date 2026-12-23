/-
The Rogers dilogarithm is increasing between zero and one.
-/
import Canon.Lemmas.ExtendedBloch.RealFiveTerm

/-!
# The Rogers dilogarithm between zero and one

* `Published2.RogersDilogarithm.re_principal_half`: the value at `1 / 2`.
* `Published2.RogersDilogarithm.strictMonoOn_re_principal`: the function is strictly increasing.
-/

namespace Published2.RogersDilogarithm

open Set
open scoped Real

/-- The value of the principal Rogers dilogarithm at `1 / 2`. -/
theorem re_principal_half : (RogersSheets.principal ((1 / 2 : ℝ) : ℂ)).re = -(π ^ 2 / 12) := by
  have h := RogersSheets.principal_add_principal_one_sub (z := ((1 / 2 : ℝ) : ℂ))
    (Complex.ofReal_mem_slitPlane.2 (by norm_num))
    (by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_mem_slitPlane.2 (by norm_num))
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring] at h
  have h2 := congrArg Complex.re h
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h2
  linarith

/-- The principal Rogers dilogarithm is strictly increasing between `0` and `1`. -/
theorem strictMonoOn_re_principal :
    StrictMonoOn (fun x : ℝ => (RogersSheets.principal x).re) (Ioo 0 1) := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ => (RogersSheets.principal x).re)
      (-(Real.log (1 - x) / x + Real.log x / (1 - x)) / 2) x := fun x hx => by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (RogersSheets.hasDerivAt_principal_ofReal hx.1 hx.2)
    rwa [Complex.reCLM_apply, Complex.ofReal_re] at h
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]
  have h1 : Real.log (1 - x) / x < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])) hx.1
  have h2 : Real.log x / (1 - x) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hx.1 hx.2) (by linarith [hx.2])
  linarith

end Published2.RogersDilogarithm
