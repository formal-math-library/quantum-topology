/-
The number of the kernel of a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Path
import Canon.Lemmas.FurtherTheory.FinitePart.GenusZero
import Canon.Lemmas.FurtherTheory.RamifiedRoot.PrimeFactor

/-!
# The number of the kernel of the curve `u = i arctan s²`, `v = -2i arctan s`

The paths lead from `p s` to `p` and from `1 / (p s)` to `1 / p`, where `0 < p < 1` and `s` tends to
`0`.

## Main results

* `FurtherTheory.ArctanCurve.primeFactor_eq`: the factor made of prime forms.
* `FurtherTheory.ArctanCurve.tendsto_coordinate_mul_primeFactor`: its limit.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold OnePoint Real

namespace FurtherTheory.ArctanCurve

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {p s : ℝ}

/-- The Bergman kernel on the path and its image. -/
theorem formAlong_bergman_mixed (hp : 0 < p) {a b : ℝ} (hb : 0 < b) :
    formAlong (fun q => formAlong (curve.bergman q) (sphereInv ∘ path p) b) (path p) a =
      (-p ^ 2 / (1 - p ^ 2 * a * b) ^ 2 : ℝ) := by
  rw [formAlong_path, formAlong_inv_path _ hp.ne' hb.ne']
  show 1 / (((p * a : ℝ) : ℂ) - (((p * b)⁻¹ : ℝ) : ℂ)) ^ 2 * _ * _ = _
  have h0 : p * b ≠ 0 := (mul_pos hp hb).ne'
  have h1 : p * a - (p * b)⁻¹ = -(1 - p ^ 2 * a * b) / (p * b) := by
    field_simp
    ring
  rw [← Complex.ofReal_sub, h1]
  norm_cast
  rw [div_pow, neg_sq]
  have := hp.ne'
  have := hb.ne'
  field_simp

/-- The integral of the Bergman kernel over the path and its image. -/
theorem integral_bergman_mixed (hp : 0 < p) (hp1 : p < 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∫ a in s..1, ∫ b in s..1,
      formAlong (fun q => formAlong (curve.bergman q) (sphereInv ∘ path p) b) (path p) a =
      (Real.log ((1 - p ^ 2) * (1 - p ^ 2 * s ^ 2) / (1 - p ^ 2 * s) ^ 2) : ℝ) := by
  have h0 : ∀ a ∈ Icc s 1, ∀ b ∈ Icc s 1, 0 < 1 - p ^ 2 * a * b := fun a ha b hb => by
    have h1 : p ^ 2 < 1 := by nlinarith
    have h2 : a * b ≤ 1 := by nlinarith [hs.1, ha.1, ha.2, hb.1, hb.2]
    have h3 : 0 ≤ a * b := mul_nonneg (hs.1.le.trans ha.1) (hs.1.le.trans hb.1)
    nlinarith
  have h1 : ∀ a ∈ Icc s 1, ∫ b in s..1,
      formAlong (fun q => formAlong (curve.bergman q) (sphereInv ∘ path p) b) (path p) a =
        (-p ^ 2 / (1 - p ^ 2 * a * 1) - -(p ^ 2 * s) / (1 - p ^ 2 * a * s) : ℝ) := fun a ha => by
    have h2 : ∀ b ∈ uIcc s 1, HasDerivAt (fun b => -(p ^ 2 * b) / (1 - p ^ 2 * a * b))
        (-p ^ 2 / (1 - p ^ 2 * a * b) ^ 2) b := fun b hb => by
      rw [uIcc_of_le hs.2.le] at hb
      refine ((((hasDerivAt_id b).const_mul (p ^ 2)).neg).div
        (((hasDerivAt_id b).const_mul (p ^ 2 * a)).const_sub 1) (h0 a ha b hb).ne').congr_deriv ?_
      simp only [id, Pi.neg_apply]
      ring
    have h3 : ContinuousOn (fun b => -p ^ 2 / (1 - p ^ 2 * a * b) ^ 2) (uIcc s 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun b hb =>
        pow_ne_zero 2 (h0 a ha b (by rwa [uIcc_of_le hs.2.le] at hb)).ne'
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2 h3.intervalIntegrable
    rw [mul_one] at h4
    rw [← h4, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun b hb => formAlong_bergman_mixed hp ?_
    rw [uIcc_of_le hs.2.le] at hb
    exact hs.1.trans_le hb.1
  have h2 : ∀ a ∈ uIcc s 1, HasDerivAt
      (fun a => Real.log (1 - p ^ 2 * a * 1) - Real.log (1 - p ^ 2 * a * s))
      (-p ^ 2 / (1 - p ^ 2 * a * 1) - -(p ^ 2 * s) / (1 - p ^ 2 * a * s)) a := fun a ha => by
    rw [uIcc_of_le hs.2.le] at ha
    have h3 : ∀ b, HasDerivAt (fun a => 1 - p ^ 2 * a * b) (-(p ^ 2 * b)) a := fun b => by
      refine ((((hasDerivAt_id a).const_mul (p ^ 2)).mul_const b).const_sub 1).congr_deriv ?_
      ring
    refine (((h3 1).log (h0 a ha 1 ⟨hs.2.le, le_rfl⟩).ne').sub
      ((h3 s).log (h0 a ha s ⟨le_rfl, hs.2.le⟩).ne')).congr_deriv ?_
    rw [mul_one (p ^ 2)]
  have h5 : ∀ b ∈ Icc s 1, ContinuousOn (fun a => 1 - p ^ 2 * a * b) (uIcc s 1) ∧
      ∀ a ∈ uIcc s 1, 1 - p ^ 2 * a * b ≠ 0 := fun b hb =>
    ⟨by fun_prop, fun a ha => (h0 a (by rwa [uIcc_of_le hs.2.le] at ha) b hb).ne'⟩
  have h6 := h5 1 ⟨hs.2.le, le_rfl⟩
  have h7 := h5 s ⟨le_rfl, hs.2.le⟩
  have h8 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2 ((continuousOn_const.div h6.1
    h6.2).sub (continuousOn_const.div h7.1 h7.2)).intervalIntegrable
  rw [intervalIntegral.integral_congr (g := fun a => ((-p ^ 2 / (1 - p ^ 2 * a * 1) -
    -(p ^ 2 * s) / (1 - p ^ 2 * a * s) : ℝ) : ℂ)) fun a ha =>
      h1 a (by rwa [uIcc_of_le hs.2.le] at ha), intervalIntegral.integral_ofReal, h8]
  have h9 : ∀ a ∈ Icc s 1, ∀ b ∈ Icc s 1, 1 - p ^ 2 * a * b ≠ 0 := fun a ha b hb =>
    (h0 a ha b hb).ne'
  have hs' : s ∈ Icc s 1 := ⟨le_rfl, hs.2.le⟩
  have h1' : (1 : ℝ) ∈ Icc s 1 := ⟨hs.2.le, le_rfl⟩
  rw [← Real.log_div (h9 1 h1' 1 h1') (h9 1 h1' s hs'),
    ← Real.log_div (h9 s hs' 1 h1') (h9 s hs' s hs'),
    ← Real.log_div (div_ne_zero (h9 1 h1' 1 h1') (h9 1 h1' s hs'))
      (div_ne_zero (h9 s hs' 1 h1') (h9 s hs' s hs'))]
  congr 2
  simp only [mul_one, mul_assoc, ← sq]
  rw [div_div_div_eq, ← sq (1 - p ^ 2 * s)]

/-- The function `arctan (p t)²` is analytic. -/
theorem analyticOnNhd_arctan_sq (p : ℝ) (K : Set ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => Real.arctan ((p * t) ^ 2)) K :=
  (contDiff_omega_iff_analyticOnNhd.1 (Real.contDiff_arctan.comp
    ((contDiff_const.mul contDiff_id).pow 2))).mono (subset_univ K)

/-- The differential of `u` along the image of the path. -/
theorem formAlong_du_inv (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    formAlong curve.du (sphereInv ∘ path p) t = -Complex.I * speed p t := by
  rw [formAlong_inv_path _ hp.ne' ht.ne', curve_du]
  show 2 * Complex.I * (((p * t)⁻¹ : ℝ) : ℂ) / (1 + (((p * t)⁻¹ : ℝ) : ℂ) ^ 4) * _ = _
  have h0 : p * t ≠ 0 := (mul_pos hp ht).ne'
  have h1 : 2 * (p * t)⁻¹ / (1 + (p * t)⁻¹ ^ 4) * -(p * t ^ 2)⁻¹ = -speed p t := by
    have h2 : 1 + (p * t)⁻¹ ^ 4 = (1 + (p * t) ^ 4) / (p * t) ^ 4 := by
      field_simp
      ring
    have := hp.ne'
    have := ht.ne'
    have : 1 + (p * t) ^ 4 ≠ 0 := by positivity
    rw [h2, speed]
    field_simp
  rw [show -Complex.I * speed p t = Complex.I * (-speed p t : ℝ) by push_cast; ring, ← h1]
  push_cast
  ring

/-- The factor of the kernel made of prime forms. -/
theorem primeFactor_eq (hp : 0 < p) (hp1 : p < 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    primeFactor curve ![cut s (path p), sphereInv ∘ cut s (path p)] =
      ((1 - p ^ 2) * (1 - p ^ 2 * s ^ 2) / (1 - p ^ 2 * s) ^ 2 /
        ((1 - s) ^ 2 * (speed p s * speed p 1)) : ℝ) := by
  have hd : deriv (fun t : ℝ => Real.arctan ((p * t) ^ 2)) = speed p :=
    funext fun t => (hasDerivAt_arctan_sq p t).deriv
  have hv : ∀ t, 0 < t → 0 < speed p t := fun t ht => by
    rw [speed]
    positivity
  have h1 : ∀ a b : ℝ, formAlong (fun q => formAlong (curve.bergman q) (path p) b) (path p) a =
      (1 / (a - b) ^ 2 : ℝ) := fun a b => by
    rw [formAlong_path, formAlong_path]
    show 1 / (((p * a : ℝ) : ℂ) - ((p * b : ℝ) : ℂ)) ^ 2 * _ * _ = _
    have := hp.ne'
    rw [← Complex.ofReal_sub, ← mul_sub]
    norm_cast
    field_simp
  have h2 : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
      formAlong (fun q => formAlong (curve.bergman q) (sphereInv ∘ path p) b) (sphereInv ∘ path p)
        a = (1 / (a - b) ^ 2 : ℝ) := fun a ha b hb => by
    have := hp.ne'
    have := ha.1.ne'
    have := hb.1.ne'
    rw [formAlong_inv_path _ hp.ne' ha.1.ne', formAlong_inv_path _ hp.ne' hb.1.ne']
    show 1 / ((((p * a)⁻¹ : ℝ) : ℂ) - (((p * b)⁻¹ : ℝ) : ℂ)) ^ 2 * _ * _ = _
    rw [← Complex.ofReal_sub,
      show (p * a)⁻¹ - (p * b)⁻¹ = -(a - b) / (p * a * b) by field_simp; ring]
    norm_cast
    rw [div_pow, neg_sq]
    field_simp
  have h3 := mul_primeFactor_eq (S := curve) (φ := fun t => Real.arctan ((p * t) ^ 2))
    (k := Complex.I) (k' := -Complex.I) (R := fun _ _ => 0) (R' := fun _ _ => 0) (γ := path p)
    (δ := sphereInv ∘ path p) hs (analyticOnNhd_arctan_sq p _)
    (fun t ht => by rw [hd]; exact hv t ht.1) Complex.I_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
    continuous_const continuous_const (fun t _ => by rw [hd, formAlong_du])
    (fun t ht => by rw [hd, formAlong_du_inv hp ht.1]) (fun a _ b _ _ => by rw [h1, add_zero])
    (fun a ha b hb _ => by rw [h2 a ha b hb, add_zero]) fun _ _ _ _ => rfl
  have hM : 0 < (1 - p ^ 2) * (1 - p ^ 2 * s ^ 2) / (1 - p ^ 2 * s) ^ 2 := by
    have h3 : p ^ 2 < 1 := by nlinarith
    have h4 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have h5 := hs.1
    have h6 := hs.2
    have h7 : 0 < 1 - p ^ 2 * s ^ 2 := by nlinarith [sq_nonneg p, sq_nonneg s]
    have h8 : 0 < 1 - p ^ 2 * s := by nlinarith [sq_nonneg p]
    have h9 : 0 < 1 - p ^ 2 := by linarith
    positivity
  rw [integral_bergman_mixed hp hp1 hs, hd] at h3
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
  refine mul_left_cancel₀ hs0 (h3.trans ?_)
  have c1 : ((speed p s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hv s hs.1).ne'
  have c2 : ((speed p 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hv 1 one_pos).ne'
  have c3 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hs.2).ne'
  rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]]
  simp only [intervalIntegral.integral_zero, add_zero, zero_div]
  rw [← Complex.ofReal_exp, Real.exp_log hM]
  generalize (1 - p ^ 2) * (1 - p ^ 2 * s ^ 2) / (1 - p ^ 2 * s) ^ 2 = M
  push_cast
  field_simp

/-- The coordinate is to first order a multiple of the parameter. -/
theorem tendsto_coordinate_div (hp : 0 < p) : Tendsto (fun s : ℝ => coordinate p s / s) (𝓝[>] 0)
    (𝓝 (p * Complex.exp (π / 4 * Complex.I))) := by
  have h1 := ((tendsto_coordinate hp).mono_right nhdsWithin_le_nhds).mul
    (tendsto_inv_pow_sub hp (k := 1) (Or.inl rfl))
  have h2 := h1.add_const (p * Complex.exp (π / 4 * Complex.I))
  rw [mul_zero, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_coordinate hp).eventually self_mem_nhdsWithin]
    with s (hs : coordinate p s ≠ 0)
  simp only [pow_one]
  field_simp
  ring

/-- The limit of the factor of the kernel made of prime forms, times the coordinate. -/
theorem tendsto_coordinate_mul_primeFactor (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun s => coordinate p s *
      primeFactor curve ![cut s (path p), sphereInv ∘ cut s (path p)]) (𝓝[>] 0)
        (𝓝 (Complex.exp (π / 4 * Complex.I) * ((1 - p ^ 2) * (1 + p ^ 4) / (4 * p ^ 3)))) := by
  have h1 : ContinuousAt (fun s : ℝ => (1 - p ^ 2) * (1 - p ^ 2 * s ^ 2) / (1 - p ^ 2 * s) ^ 2 *
      (1 + (p * s) ^ 4) / ((1 - s) ^ 2 * (2 * p ^ 2 * speed p 1))) 0 := by
    have h2 : speed p 1 ≠ 0 := by
      rw [speed]
      positivity
    have := hp.ne'
    exact ContinuousAt.div (ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop)
      (by simp)) (by fun_prop)) (by fun_prop) (by simp [h2, this])
  have h2 := (tendsto_coordinate_div hp).mul ((Complex.continuous_ofReal.tendsto _).comp
    (h1.tendsto.mono_left nhdsWithin_le_nhds))
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq : (1 + p ^ 4 : ℂ) ≠ 0 := by exact_mod_cast (show (1 + p ^ 4 : ℝ) ≠ 0 by positivity)
  convert h2.congr' ?_ using 2
  · rw [speed]
    push_cast
    simp only [mul_one, mul_zero, sub_zero]
    field_simp
    norm_num
    ring
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
    have h3 : speed p s = 2 * p ^ 2 * s / (1 + (p * s) ^ 4) := rfl
    rw [primeFactor_eq hp hp1 hs, Function.comp_apply, h3]
    generalize (1 - p ^ 2) * (1 - p ^ 2 * s ^ 2) / (1 - p ^ 2 * s) ^ 2 = M
    push_cast
    field_simp

/-- The integral of `v du` along the parts of the path and of its image. -/
theorem tendsto_action (hp : 0 < p) :
    Tendsto (fun s =>
      (∫ t in (0 : ℝ)..1, cut s (branch p) t * formAlong curve.du (cut s (path p)) t) +
        ∫ t in (0 : ℝ)..1, -cut s (branch p) t * formAlong curve.du (sphereInv ∘ cut s (path p)) t)
      (𝓝[>] 0) (𝓝 (2 * ∫ t in (0 : ℝ)..1, branch p t * formAlong curve.du (path p) t)) := by
  have h0 : Continuous fun t => branch p t * formAlong curve.du (path p) t := by
    have h1 := continuous_speed p
    simp only [formAlong_du, branch]
    fun_prop
  have h1 : Tendsto (fun s => ∫ t in s..1, branch p t * formAlong curve.du (path p) t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, branch p t * formAlong curve.du (path p) t)) := by
    have h2 := (intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
      (fun a b => h0.intervalIntegrable a b) 1).neg.congr fun s =>
        (intervalIntegral.integral_symm 1 s).symm
    exact (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (h1.const_mul 2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have h2 := integral_mul_formAlong_cut ⟨hs.1.le, hs.2.le⟩ (fun t => -branch p t) curve.du
    (sphereInv ∘ path p)
  rw [integral_mul_formAlong_cut ⟨hs.1.le, hs.2.le⟩, two_mul]
  refine congrArg _ (Eq.trans ?_ h2.symm)
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hs.2.le] at ht
  show _ = -branch p t * formAlong curve.du (sphereInv ∘ path p) t
  rw [formAlong_du_inv hp (hs.1.trans_le ht.1), formAlong_du]
  ring

/-- The limit of the number of the kernel, times the coordinate. -/
def limit (p : ℝ) (ħ : ℂ) : ℂ :=
  Complex.exp (2 * (∫ t in (0 : ℝ)..1, branch p t * formAlong curve.du (path p) t) / ħ) *
    (Complex.exp (π / 4 * Complex.I) * ((1 - p ^ 2) * (1 + p ^ 4) / (4 * p ^ 3)))

/-- It is not zero. -/
theorem limit_ne_zero (hp : 0 < p) (hp1 : p < 1) (ħ : ℂ) : limit p ħ ≠ 0 := by
  have h : ((1 - p ^ 2) * (1 + p ^ 4) / (4 * p ^ 3) : ℂ) ≠ 0 := by
    have : (1 - p ^ 2) * (1 + p ^ 4) / (4 * p ^ 3) ≠ 0 := by
      have : 0 < 1 - p ^ 2 := by nlinarith
      positivity
    exact_mod_cast this
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.exp_ne_zero _) h)

/-- The number of the kernel for the parts of the path and of its image. -/
theorem tendsto_kernel (hp : 0 < p) (hp1 : p < 1) {vA vB : Fin 0 → ℝ → ℂ}
    (h : ∀ i, IsLogBranch ℓ (noCycles i) (vA i) ∧ IsLogBranch ℓ (noCycles i) (vB i))
    (hv : ∀ s k, IsLogBranch ℓ (![cut s (path p), sphereInv ∘ cut s (path p)] k)
      (![cut s (branch p), -cut s (branch p)] k)) (μ ν : Fin 0 → ℂ) (ħ : ℂ) :
    Tendsto (fun s => coordinate p s * (nonperturbativeKernel curve h (hv s) μ ν ħ).1) (𝓝[>] 0)
      (𝓝 (limit p ħ)) := by
  refine ((((tendsto_action hp).div_const ħ).cexp).mul
    (tendsto_coordinate_mul_primeFactor hp hp1)).congr fun s => ?_
  rw [nonperturbativeKernel_fst_of_genus_zero, Fin.sum_univ_two]
  exact mul_left_comm _ _ _

end FurtherTheory.ArctanCurve

end
