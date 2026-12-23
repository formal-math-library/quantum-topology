import Canon.Lemmas.GopakumarVafa.LogSinhcDerivatives
import Canon.Lemmas.GopakumarVafa.MeshSum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The genus-zero coefficient of the three-sphere free energy

## Main results

* `GopakumarVafa.integral_meshFun`: the genus-zero integral as a trilogarithm and a cubic.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace GopakumarVafa

/-- The second antiderivative of `logSinhc` that vanishes to first order at the origin. -/
def logSinhcPrim (x : ℝ) : ℝ :=
  x ^ 3 / 12 - expSum (-3) x + expSum (-3) 0 - π ^ 2 / 6 * x - x * (x * log x) / 2
    + 3 / 4 * x ^ 2

/-- The first antiderivative of `logSinhc` that vanishes at the origin. -/
def logSinhcPrim' (x : ℝ) : ℝ :=
  x ^ 2 / 4 + expSum (-2) x - π ^ 2 / 6 - x * log x + x

theorem continuousOn_logSinhcPrim : ContinuousOn logSinhcPrim (Ici 0) := by
  have h := continuousOn_expSum (k := -3) (by norm_num)
  have hl : ContinuousOn (fun x : ℝ => x * log x) (Ici 0) := continuous_mul_log.continuousOn
  exact (((((by fun_prop : ContinuousOn (fun x : ℝ => x ^ 3 / 12) (Ici 0)).sub h).add
    continuousOn_const).sub (continuousOn_const.mul continuousOn_id)).sub
    ((continuousOn_id.mul hl).div_const _)).add (by fun_prop)

theorem continuousOn_logSinhcPrim' : ContinuousOn logSinhcPrim' (Ici 0) := by
  have h := continuousOn_expSum (k := -2) le_rfl
  have hl : ContinuousOn (fun x : ℝ => x * log x) (Ici 0) := continuous_mul_log.continuousOn
  exact (((((by fun_prop : ContinuousOn (fun x : ℝ => x ^ 2 / 4) (Ici 0)).add h).sub
    continuousOn_const).sub hl).add continuousOn_id)

theorem hasDerivAt_logSinhcPrim {x : ℝ} (hx : 0 < x) :
    HasDerivAt logSinhcPrim (logSinhcPrim' x) x := by
  refine (((((((hasDerivAt_pow 3 x).div_const 12).sub (hasDerivAt_expSum (-3) hx)).add_const
      (expSum (-3) 0)).sub ((hasDerivAt_id x).const_mul (π ^ 2 / 6))).sub
      (((hasDerivAt_id x).mul ((hasDerivAt_id x).mul (hasDerivAt_log hx.ne'))).div_const 2)).add
      ((hasDerivAt_pow 2 x).const_mul (3 / 4))).congr_deriv ?_
  norm_num [logSinhcPrim']
  field_simp
  ring

theorem hasDerivAt_logSinhcPrim' {x : ℝ} (hx : 0 < x) :
    HasDerivAt logSinhcPrim' (logSinhc x) x := by
  refine ((((((hasDerivAt_pow 2 x).div_const 4).add (hasDerivAt_expSum (-2) hx)).sub_const
      (π ^ 2 / 6)).sub ((hasDerivAt_id x).mul (hasDerivAt_log hx.ne'))).add
      (hasDerivAt_id x)).congr_deriv ?_
  norm_num [logSinhc_eq hx]
  field_simp
  ring

/-- The genus-zero integral: `t ^ 2 ∫₀¹ (1 - u) log (sinh (t u / 2) / (t u / 2)) du` is a cubic
in `t`, less `Li₃(e^{-t})` and `t ^ 2 log t / 2`. -/
theorem integral_meshFun {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..1, meshFun t u = logSinhcPrim t / t ^ 2 := by
  have hmap : MapsTo (fun u : ℝ => t * u) (Icc 0 1) (Ici 0) := fun u hu =>
    mul_nonneg ht.le hu.1
  have hcont : ContinuousOn
      (fun u : ℝ => (logSinhcPrim (t * u) + (t - t * u) * logSinhcPrim' (t * u)) / t ^ 2)
      (Icc 0 1) := by
    have h1 := continuousOn_logSinhcPrim.comp (continuousOn_const.mul continuousOn_id) hmap
    have h2 := continuousOn_logSinhcPrim'.comp (continuousOn_const.mul continuousOn_id) hmap
    exact (h1.add ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      h2)).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont (fun u hu => ?_)
    ((contDiff_meshFun t (n := 0)).continuous.intervalIntegrable _ _)]
  · simp [logSinhcPrim, logSinhcPrim', expSum_neg_two_zero]
  · have hu' : 0 < t * u := mul_pos ht hu.1
    have hm : HasDerivAt (fun u : ℝ => t * u) t u := by
      simpa using (hasDerivAt_id u).const_mul t
    refine ((((hasDerivAt_logSinhcPrim hu').comp u hm).add ((hm.const_sub t).mul
      ((hasDerivAt_logSinhcPrim' hu').comp u hm))).div_const (t ^ 2)).congr_deriv ?_
    rw [meshFun, Function.comp_apply]
    field_simp
    ring

end GopakumarVafa
