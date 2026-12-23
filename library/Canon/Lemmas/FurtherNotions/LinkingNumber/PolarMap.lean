/-
Smooth maps of the plane given in polar coordinates.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Maps of the plane in polar coordinates

A smooth function `f (r, s)` with period `2π` in the angle `s` gives the map
`FurtherNotions.LinkingNumber.polarMap f` of the complex plane with the value `f (r, s)` at `r e^{is}`.
It is smooth off the origin, and it is an immersion at `r e^{is}` if the two partial derivatives of
`f` are linearly independent at `(r, s)`.
-/

open Complex

noncomputable section

namespace FurtherNotions.LinkingNumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}

/-- The map of the plane given by the function `f` in polar coordinates. -/
def polarMap (f : ℝ × ℝ → E) (z : ℂ) : E := f (‖z‖, arg z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The value of a map of the plane at a point given in polar coordinates. -/
theorem polarMap_mul_exp (hp : ∀ r s, f (r, s + 2 * Real.pi) = f (r, s)) {r : ℝ} (hr : 0 < r)
    (s : ℝ) : polarMap f (r * exp (s * I)) = f (r, s) := by
  have h1 : ‖(r : ℂ) * exp (s * I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
  have h2 : arg ((r : ℂ) * exp (s * I)) = toIocMod Real.two_pi_pos (-Real.pi) s := by
    rw [arg_real_mul _ hr, arg_exp_mul_I]
  have h3 : Function.Periodic (fun s => f (r, s)) (2 * Real.pi) := hp r
  rw [polarMap, h1, h2, toIocMod]
  exact h3.sub_zsmul_eq _

/-- A map of the plane that is smooth in polar coordinates is smooth off the origin. -/
theorem contDiffAt_polarMap {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hp : ∀ r s, f (r, s + 2 * Real.pi) = f (r, s)) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n (polarMap f) z := by
  have h1 : ContDiffAt ℝ n (fun w : ℂ => f (‖w‖, (log (w / z)).im + arg z)) z := by
    refine hf.contDiffAt.comp z ((contDiffAt_norm ℝ hz).prodMk ?_)
    refine ContDiffAt.add ?_ contDiffAt_const
    have h2 : ContDiffAt ℝ n log (z / z) := by
      rw [div_self hz]
      exact (contDiffAt_log one_mem_slitPlane).restrict_scalars ℝ
    have h3 : ContDiffAt ℝ n (fun w : ℂ => log (w / z)) z :=
      ContDiffAt.comp (g := log) (f := fun w : ℂ => w / z) z h2 (contDiffAt_id.div_const z)
    exact imCLM.contDiff.contDiffAt.comp z h3
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  have h3 : Function.Periodic (fun s => f (‖w‖, s)) (2 * Real.pi) := hp _
  have h4 : ((arg (w / z) + arg z : ℝ) : Real.Angle) = arg w := by
    rw [Real.Angle.coe_add, arg_div_coe_angle hw hz, sub_add_cancel]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h4
  show f (‖w‖, arg w) = f (‖w‖, (log (w / z)).im + arg z)
  rw [log_im, show arg (w / z) + arg z = arg w + k • (2 * Real.pi) by
    rw [zsmul_eq_mul]
    linarith]
  exact ((h3.zsmul k) _).symm

/-- A map of the plane is an immersion where its two partial derivatives in polar coordinates are
linearly independent. -/
theorem injective_fderiv_polarMap (hf : ContDiff ℝ 1 f)
    (hp : ∀ r s, f (r, s + 2 * Real.pi) = f (r, s)) {r : ℝ} (hr : 0 < r) (s : ℝ) {x y : E}
    (hx : HasDerivAt (fun v => f (v, s)) x r) (hy : HasDerivAt (fun t => f (r, t)) y s)
    (hxy : LinearIndependent ℝ ![x, y]) :
    Function.Injective (fderiv ℝ (polarMap f) (r * exp (s * I))) := by
  set e := exp (s * I) with he
  have he0 : e ≠ 0 := exp_ne_zero _
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd := ((contDiffAt_polarMap hf hp (mul_ne_zero hr0 he0)).differentiableAt
    one_ne_zero).hasFDerivAt
  set L := fderiv ℝ (polarMap f) (r * e)
  -- the partial derivatives
  have h1 : L e = x := by
    have h2 : HasDerivAt (fun v : ℝ => (v : ℂ) * e) e r := by
      simpa using (hasDerivAt_id r).ofReal_comp.mul_const e
    have h3 : HasDerivAt (fun v : ℝ => polarMap f (v * e)) (L e) r :=
      HasFDerivAt.comp_hasDerivAt (l := polarMap f) (f := fun v : ℝ => (v : ℂ) * e) r hd h2
    refine (h3.congr_of_eventuallyEq ?_).unique hx
    filter_upwards [isOpen_Ioi.mem_nhds hr] with v hv
    exact (polarMap_mul_exp hp hv s).symm
  have h4 : L (r * (e * I)) = y := by
    have h2 : HasDerivAt (fun t : ℝ => (r : ℂ) * exp (t * I)) (r * (e * I)) s := by
      have h5 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) s :=
        (hasDerivAt_id s).ofReal_comp.mul_const I
      rw [one_mul] at h5
      exact h5.cexp.const_mul _
    have h3 : HasDerivAt (fun t : ℝ => polarMap f (r * exp (t * I))) (L (r * (e * I))) s :=
      HasFDerivAt.comp_hasDerivAt (l := polarMap f) (f := fun t : ℝ => (r : ℂ) * exp (t * I))
        s hd h2
    refine (h3.congr_of_eventuallyEq ?_).unique hy
    exact Filter.Eventually.of_forall fun t => (polarMap_mul_exp hp hr t).symm
  -- every vector is a combination of the two directions
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h5 : v = (v / e).re • e + ((v / e).im / r) • ((r : ℂ) * (e * I)) := by
    have h6 : v = (v / e) * e := (div_mul_cancel₀ v he0).symm
    conv_lhs => rw [h6, ← re_add_im (v / e)]
    rw [real_smul, real_smul, ofReal_div]
    field_simp
  rw [h5, map_add, map_smul, map_smul, h1, h4] at hv
  obtain ⟨h7, h8⟩ := LinearIndependent.pair_iff.1 hxy _ _ hv
  rw [h5, h7, h8, zero_smul, zero_smul, add_zero]

end FurtherNotions.LinkingNumber
