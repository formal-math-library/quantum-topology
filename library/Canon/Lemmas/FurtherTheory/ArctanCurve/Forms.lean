/-
The first forms of a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Curve
import Canon.Lemmas.StatementNotions.EynardOrantin.LowOrder

/-!
# The forms of level one of the curve `u = i arctan s²`, `v = -2i arctan s`

## Main results

* `FurtherTheory.ArctanCurve.form_zero_three`: the form `ω^0_3`.
* `FurtherTheory.ArctanCurve.form_one_one`: the form `ω^1_1`.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold OnePoint

namespace FurtherTheory.ArctanCurve

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The ramification points are `0` and `∞`. -/
theorem mem_ramification {p : OnePoint ℂ} : p ∈ curve.ramification ↔ p = (0 : ℂ) ∨ p = ∞ := by
  simp [curve, ramification]

/-- The form `ω^0_3`. -/
theorem form_zero_three {s : Fin 3 → ℂ} (hs : ∀ i, s i ≠ 0) :
    curve.form 0 3 (fun i => (s i : OnePoint ℂ)) = (∏ i, (s i ^ 2)⁻¹ - 1) / 4 := by
  have hy : ∀ a ∈ curve.ramification, curve.dv a ≠ 0 := fun a ha => by
    rw [curve_dv]
    rcases mem_ramification.1 ha with rfl | rfl <;> simp [dy]
  have hx : deriv (fun s : ℂ => 2 * Complex.I * s / (1 + s ^ 4)) 0 = 2 * Complex.I := by
    refine HasDerivAt.deriv ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Complex.I)).div
      (((hasDerivAt_id (0 : ℂ)).pow 4).const_add 1) (by simp)).congr_deriv ?_)
    simp
  rw [SpectralCurve.form_zero_three hy fun i h => by simpa [hs i] using mem_ramification.1 h,
    curve_du, curve_dv]
  show ∑ a ∈ Finset.cons ((0 : ℂ) : OnePoint ℂ) {(∞ : OnePoint ℂ)} (by simp),
    bergman (s 0) a * bergman (s 1) a * bergman (s 2) a /
      (deriv (chartCoeff dx a) (extChartAt 𝓘(ℂ) a a) * dy a) = _
  rw [Finset.sum_cons, Finset.sum_singleton, chartCoeff_dx_infty, funext (chartCoeff_coe dx 0),
    SphereForms.extChartAt_coe, SphereForms.extChartAt_infty]
  have h1 : deriv (fun s : ℂ => dx s) 0 = 2 * Complex.I := hx
  have h2 : deriv (fun s : ℂ => -(2 * Complex.I * s / (1 + s ^ 4))) 0 = -(2 * Complex.I) := by
    rw [deriv.fun_neg, hx]
  rw [h1, h2, Fin.prod_univ_three]
  simp only [bergman, dy, OnePoint.elim_some, OnePoint.elim_infty]
  have hI := Complex.I_sq
  have := hs 0; have := hs 1; have := hs 2
  field_simp
  rw [hI]
  ring

/-- The first derivatives of `1 / (1 + s²)` at `0`. -/
theorem iteratedDeriv_two : iteratedDeriv 1 (fun s : ℂ => 1 / (1 + s ^ 2)) 0 = 0 ∧
    iteratedDeriv 2 (fun s : ℂ => 1 / (1 + s ^ 2)) 0 = -2 := by
  have h1 : ∀ᶠ s : ℂ in 𝓝 0, 1 + s ^ 2 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simp)
  have h2 : deriv (fun s : ℂ => 1 / (1 + s ^ 2)) =ᶠ[𝓝 0] fun s => -(2 * s) / (1 + s ^ 2) ^ 2 := by
    filter_upwards [h1] with s hs
    refine HasDerivAt.deriv ((((hasDerivAt_id s).pow 2).const_add 1).fun_inv hs
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s => one_div _) |>.congr_deriv ?_)
    simp
  have h3 : HasDerivAt (fun s : ℂ => -(2 * s) / (1 + s ^ 2) ^ 2) (-2) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).const_mul 2).neg).div
      ((((hasDerivAt_id (0 : ℂ)).pow 2).const_add 1).pow 2) (by simp)).congr_deriv ?_
    simp
  refine ⟨by rw [iteratedDeriv_one, h2.self_of_nhds]; simp, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2.deriv_eq, h3.deriv]

/-- The integral of `ds / (1 + s²)` between opposite points near `0`. -/
theorem exists_valueDiff : ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
    valueDiff (fun s => 1 / (1 + s ^ 2)) z (-z) = z * (2 - 2 / 3 * z ^ 2 + z ^ 3 * E z) := by
  obtain ⟨G, hG, hd, hv⟩ := exists_valueDiff_eq_sub (dy := fun s : ℂ => 1 / (1 + s ^ 2)) (a := 0)
    (AnalyticAt.div (by fun_prop) (by fun_prop) (by simp))
  obtain ⟨F, hF, hT⟩ := hG.exists_eq_sum_add_pow_mul 4
  have hF' : AnalyticAt ℂ (fun z => F (-z)) 0 :=
    AnalyticAt.fun_comp (g := F) (by simpa using hF) analyticAt_id.neg
  refine ⟨fun z => F z - F (-z), hF.sub hF', ?_⟩
  have h1 : iteratedDeriv 1 G 0 = 1 := by rw [iteratedDeriv_one, hd.self_of_nhds]; simp
  have h2 : iteratedDeriv 2 G 0 = 0 := by
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_two.1]
  have h3 : iteratedDeriv 3 G 0 = -2 := by
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_two.2]
  have hlim : Tendsto (fun z : ℂ => (z, -z)) (𝓝 0) (𝓝 (0, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hlim.eventually hv] with z hz
  rw [hz, hT z, hT (-z)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, h2, h3, Nat.factorial, smul_eq_mul]
  push_cast
  ring

/-- The residue in the recursion for `ω^1_1` at a ramification point. -/
theorem hasCircleResidue_one_one {E : ℂ → ℂ} (hE : AnalyticAt ℂ E 0) {c : ℂ} (hc : c ≠ 0) (κ : ℂ) :
    HasCircleResidue (fun z => κ * (1 + z ^ 4) /
      (16 * z ^ 3 * (c ^ 2 - z ^ 2) * (2 - 2 / 3 * z ^ 2 + z ^ 3 * E z))) 0
        (κ / 32 * (1 / c ^ 4 + 1 / (3 * c ^ 2))) := by
  set Y : ℂ → ℂ := fun z => 2 - 2 / 3 * z ^ 2 + z ^ 3 * E z with hY
  have hYa : AnalyticAt ℂ Y 0 := by fun_prop
  have hR : AnalyticAt ℂ (fun z => κ / 32 * (z * (20 / 3 * c ^ 4 + 2 * (3 + c ^ 2)) -
      2 / 3 * (3 + c ^ 2) * z ^ 3 - E z * (3 * c ^ 4 + c ^ 4 * z ^ 2 - (3 + c ^ 2) * z ^ 4)) /
        ((c ^ 2 - z ^ 2) * Y z * (3 * c ^ 4))) 0 :=
    AnalyticAt.div (by fun_prop) (by fun_prop) (by simp [hY, hc])
  have h := ((((hasCircleResidue_pow_inv 0 3).const_mul (κ / (32 * c ^ 2))).add
    ((hasCircleResidue_pow_inv 0 1).const_mul (κ / 32 * (1 / c ^ 4 + 1 / (3 * c ^ 2))))).add
      (hasCircleResidue_analytic hR))
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), c ^ 2 - z ^ 2 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simpa using hc)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), Y z ≠ 0 := hYa.continuousAt.eventually_ne (by simp [hY])
  have h3 := h.congr (g := fun z => κ * (1 + z ^ 4) / (16 * z ^ 3 * (c ^ 2 - z ^ 2) * Y z)) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1,
      mem_nhdsWithin_of_mem_nhds h2] with z (hz : z ≠ 0) h4 h5
    simp only [sub_zero, pow_one]
    field_simp
    simp only [hY]
    ring)
  simpa using h3

/-- A constant factor of the integral between two points. -/
theorem valueDiff_const_mul (k : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    valueDiff (fun s => k * f s) z w = k * valueDiff f z w := by
  rw [valueDiff, intervalIntegral.integral_const_mul, valueDiff]
  ring

/-- The contribution of a ramification point to `ω^1_1`, in its coordinate. -/
theorem residue_one_one {a p : OnePoint ℂ} {c κ k : ℂ} (hc : c ≠ 0) (hk : k ^ 2 = -4)
    (hB : chartCoeff (bergman p) a = fun w => κ * (1 / (c - w) ^ 2))
    (hx : chartCoeff dx a = fun w => k * w / (1 + w ^ 4))
    (hy : chartCoeff dy a = fun w => -k * (1 / (1 + w ^ 2)))
    (hBB : ∀ z, z ≠ 0 → chartCoeff₂ bergman a z (-z) = 1 / (2 * z) ^ 2) :
    residue (fun z => curve.kernel a p z * deriv (curve.conj a) z *
      chartCoeff₂ curve.bergman a z (curve.conj a z)) 0 =
        κ / 32 * (1 / c ^ 4 + 1 / (3 * c ^ 2)) := by
  obtain ⟨E, hE, hv⟩ := exists_valueDiff
  refine ((hasCircleResidue_one_one hE hc κ).congr ?_).residue_eq
  have hlim : Tendsto (fun z : ℂ => (z, -z)) (𝓝 0) (𝓝 (0, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), valueDiff (fun w => 1 / (c - w) ^ 2) z (-z) =
      1 / (c - z) - 1 / (c - -z) :=
    hlim.eventually (eventually_valueDiff_kernel (a := 0) hc fun _ _ => rfl)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), c ^ 2 - z ^ 2 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simpa using hc)
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + z ^ 4 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simp)
  have h5 : ∀ᶠ z in 𝓝 (0 : ℂ), 2 - 2 / 3 * z ^ 2 + z ^ 3 * E z ≠ 0 :=
    (ContinuousAt.add (by fun_prop) ((continuous_pow 3).continuousAt.mul
      hE.continuousAt)).eventually_ne (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hv, mem_nhdsWithin_of_mem_nhds h1,
    mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds h3, mem_nhdsWithin_of_mem_nhds h5]
    with z (hz : z ≠ 0) hv h1 h2 h3 h5
  have h6 : chartIntegral (bergman p) a (-z) z = κ * (1 / (c - z) - 1 / (c - -z)) := by
    rw [← h1, ← valueDiff_const_mul, ← hB]
    rfl
  have h7 : chartIntegral dy a (-z) z = -k * (z * (2 - 2 / 3 * z ^ 2 + z ^ 3 * E z)) := by
    rw [← hv, ← valueDiff_const_mul, ← hy]
    rfl
  have h8 : deriv (fun w : ℂ => -w) z = -1 := by simp
  have h9 : c - z ≠ 0 := fun e => h2 (by linear_combination (c + z) * e)
  have h10 : c + z ≠ 0 := fun e => h2 (by linear_combination (c - z) * e)
  have hk0 : k ≠ 0 := fun e => by simp [e] at hk
  rw [SpectralCurve.kernel, curve_du, curve_dv]
  show -(1 / 2) * chartIntegral (bergman p) a (-z) z / (chartIntegral dy a (-z) z *
    chartCoeff dx a z) * deriv (fun w : ℂ => -w) z * chartCoeff₂ bergman a z (-z) = _
  rw [h6, h7, h8, hBB z hz, hx, sub_neg_eq_add]
  field_simp
  rw [hk]
  ring

/-- The form `ω^1_1`. -/
theorem form_one_one {s : ℂ} (hs : s ≠ 0) : curve.form 1 1 (fun _ => (s : OnePoint ℂ)) =
    (1 / s ^ 4 + 1 / (3 * s ^ 2) - s ^ 2 - 1 / 3) / 32 := by
  have h0 := residue_one_one (a := ((0 : ℂ) : OnePoint ℂ)) (p := s) (κ := 1) (k := 2 * Complex.I) hs
    (by rw [mul_pow, Complex.I_sq]; norm_num)
    (by
      rw [funext (chartCoeff_coe (bergman s) 0)]
      funext w
      rw [one_mul]
      rfl)
    (funext (chartCoeff_coe dx 0))
    (by
      rw [funext (chartCoeff_coe dy 0)]
      funext w
      show -2 * Complex.I / (1 + w ^ 2) = _
      ring)
    fun z _ => by
      rw [chartCoeff₂, chartCoeff_coe, chartCoeff_coe]
      show 1 / (z - -z) ^ 2 = _
      ring
  have h1 := residue_one_one (a := (∞ : OnePoint ℂ)) (p := s) (κ := -1 / s ^ 2)
    (k := -(2 * Complex.I)) (inv_ne_zero hs) (by rw [neg_sq, mul_pow, Complex.I_sq]; norm_num)
    (by
      funext w
      rw [chartCoeff_bergman_infty, show s⁻¹ - w = (1 - s * w) / s by field_simp]
      field_simp)
    (by
      rw [chartCoeff_dx_infty]
      funext w
      ring)
    (by
      rw [chartCoeff_dy_infty]
      funext w
      ring)
    fun z hz => by
      rw [chartCoeff₂, chartCoeff_infty _ hz, chartCoeff_bergman_infty]
      show -(-1 / (1 - z⁻¹ * -z) ^ 2) / z ^ 2 = _
      rw [show 1 - z⁻¹ * -z = 2 by field_simp; norm_num]
      field_simp
  rw [SpectralCurve.form_one_one]
  show ∑ a ∈ Finset.cons ((0 : ℂ) : OnePoint ℂ) {(∞ : OnePoint ℂ)} (by simp), _ = _
  rw [Finset.sum_cons, Finset.sum_singleton, SphereForms.extChartAt_coe,
    SphereForms.extChartAt_infty, h0, h1]
  field_simp
  ring

end FurtherTheory.ArctanCurve

end
