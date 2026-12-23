/-
Bounds of monopole trajectories in a gauge of the slices.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator
import Canon.Lemmas.SeibergWitten.Compactness.SmoothCoulomb

/-!
# Trajectories in a gauge of the three-manifold

A trajectory of bounded energy has a slice of bounded speed. A gauge transformation of the
three-manifold makes this slice bounded in `L²`; the other slices stay near it.

## Main results

* `FurtherProofs.MonopoleKnot.exists_fieldNorm_gaugeField_le_of_gradient`: fields with bounded
  gradient.
* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_fieldNorm_gaugeField_le`: trajectories of
  bounded energy.
-/

open scoped ContDiff Quaternion
open Set Manifold Manifold.FrameHodge MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

include he in
omit [T2Space Y] in
/-- The norm of a field as the norm of a real function. -/
theorem exists_norm_eq_fieldNorm {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    ∃ G : Lp ℝ 2 (frameVolume e), (∀ᵐ y ∂frameVolume e, G y = √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2)) ∧
      ‖G‖ = fieldNorm e 0 x := by
  have hc : Continuous fun y => √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) :=
    ((hx.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hx.1.continuous).pow 2)).sqrt
  have := isFiniteMeasure_frameVolume he
  have hm : MemLp (fun y => √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2)) 2 (frameVolume e) :=
    hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hm.toLp, hm.coeFn_toLp, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ fieldNorm e 0 x from Real.sqrt_nonneg _),
    fieldNorm_zero_sq, PropertyP.norm_sq_eq_integral hm.coeFn_toLp]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The Seiberg–Witten equations of a pair with doubled spinor are the gradient. -/
theorem seibergWittenAt_two_smul {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (y : Y) :
    seibergWittenAt he u 0 y (((2 : ℝ) • x.2 y, x.1 y),
      fun i => frameDeriv e i (fun y => ((2 : ℝ) • x.2 y, x.1 y)) y) =
        ((-2 : ℝ) • (gradient he u (fun _ => 0) x).2 y, -(gradient he u (fun _ => 0) x).1 y) := by
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (2 : ℝ) • x.2 y :=
    (contMDiff_const (c := (2 : ℝ)) (I' := 𝓘(ℝ, ℝ))).smul hx.2
  have hd : ∀ i, frameDeriv e i (fun y => ((2 : ℝ) • x.2 y, x.1 y)) y =
      ((2 : ℝ) • frameDeriv e i x.2 y, frameDeriv e i x.1 y) := fun i => by
    have hm := (h2.prodMk_space hx.1).mdifferentiableAt (x := y) (by simp)
    refine Prod.ext ((frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      hm).symm.trans ?_) (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      hm).symm
    exact frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hx.2.mdifferentiableAt (by simp))
  have hda : (fun i => frameDeriv e i x.1 y) = fun i j => frameDeriv e i (fun y => x.1 y j) y :=
    funext fun i => funext fun j => (frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j)
        (hx.1.mdifferentiableAt (by simp))).symm
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [seibergWittenAt, hd]
    rw [show (fun i => (2 : ℝ) • frameDeriv e i x.2 y) = (2 : ℝ) • fun i => frameDeriv e i x.2 y
      from rfl, dirac_smul]
    simp [gradient, diracOperator]
  · simp only [seibergWittenAt, hd, hda, im_quadratic_eq_cliffordCLM, gradient, starCurvature,
      Pi.neg_apply]
    simp
    ring

/-- A pair of the size of a field. -/
private theorem norm_pair_le (r : ℝ) (Φ : ℍ[ℝ]) (a : Fin 3 → ℝ) (hr : 1 ≤ r) :
    ‖(r • Φ, a)‖ ≤ r * √(‖Φ‖ ^ 2 + ∑ i, a i ^ 2) := by
  have h4 : 0 ≤ ∑ i, a i ^ 2 := by positivity
  have h0 := Real.sqrt_nonneg (‖Φ‖ ^ 2 + ∑ i, a i ^ 2)
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr)]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right h4))
      (zero_le_one.trans hr)
  · refine ((pi_norm_le_iff_of_nonneg h0).2 fun i => Real.abs_le_sqrt
      ((Finset.single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _)))).trans ?_
    exact le_mul_of_one_le_left h0 hr

/-- A field of the size of a pair. -/
private theorem sqrt_le_norm_pair (Φ : ℍ[ℝ]) (a : Fin 3 → ℝ) :
    √(‖Φ‖ ^ 2 + ∑ i, a i ^ 2) ≤ 2 * ‖((2 : ℝ) • Φ, a)‖ := by
  have h1 : 2 * ‖Φ‖ ≤ ‖((2 : ℝ) • Φ, a)‖ :=
    (norm_smul_of_nonneg zero_le_two Φ).symm.trans_le (norm_fst_le ((2 : ℝ) • Φ, a))
  have h2 : ∀ i, a i ^ 2 ≤ ‖((2 : ℝ) • Φ, a)‖ ^ 2 := fun i => (sq_abs (a i)).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm a i).trans
      (norm_snd_le ((2 : ℝ) • Φ, a))) 2)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_three]
  nlinarith [h2 0, h2 1, h2 2, norm_nonneg Φ]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Slices with bounded gradient are bounded in a suitable gauge.** -/
theorem exists_fieldNorm_gaugeField_le_of_gradient (B : ℝ) :
    ∃ C : ℝ, ∀ x : MonopoleFloer.Field Y, IsSmoothField x →
      fieldNorm e 0 (gradient he u (fun _ => 0) x) ≤ B →
      ∃ g ∈ gaugeGroup Y, fieldNorm e 0 (gaugeField he u g x) ≤ C := by
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu hu0
  obtain ⟨Q, hQ⟩ := exists_monopoleQuadraticLp hE he hu hu0
  obtain ⟨F₀, hF₀⟩ := exists_monopoleConstLp he hu hu0 0 MemLp.zero'
  have hF : ∀ c, ⇑(F₀ + L c + Q c c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u 0 x (c.1 x) :=
    fun c => (coeFn_monopoleValue hF₀ hL hQ c).1
  obtain ⟨C, hC⟩ := exists_contMDiff_gauge_norm_le hE ⟨hu, hu0⟩ (fun _ => MemLp.zero') hF (2 * B)
  refine ⟨2 * C, fun x hx hB => ?_⟩
  have hγs : IsSmoothField (gradient he u (fun _ => 0) x) :=
    isSmoothField_gradient he (contMDiff_direction he u hu hu0) hx
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun y => ((2 : ℝ) • x.2 y, x.1 y) :=
    ((contMDiff_const (c := (2 : ℝ)) (I' := 𝓘(ℝ, ℝ))).smul hx.2).prodMk_space hx.1
  have hval : ‖F₀ + L (smoothJet he hv) + Q (smoothJet he hv) (smoothJet he hv)‖ ≤ 2 * B := by
    obtain ⟨G, hG, hGn⟩ := exists_norm_eq_fieldNorm he hγs
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 2) ?_).trans
      (mul_le_mul_of_nonneg_left (hGn.trans_le hB) zero_le_two)
    filter_upwards [hF (smoothJet he hv), coeFn_smoothJet he hv, hG] with y h1 h2 h3
    rw [h1, h2, h3, seibergWittenAt_two_smul he hx, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h4 := norm_pair_le 2 ((gradient he u (fun _ => 0) x).2 y)
      ((gradient he u (fun _ => 0) x).1 y) one_le_two
    rwa [show ‖((-2 : ℝ) • (gradient he u (fun _ => 0) x).2 y,
      -(gradient he u (fun _ => 0) x).1 y)‖ = ‖((2 : ℝ) • (gradient he u (fun _ => 0) x).2 y,
        (gradient he u (fun _ => 0) x).1 y)‖ by rw [← norm_neg, Prod.neg_mk, neg_neg, neg_smul,
          neg_neg]]
  obtain ⟨g, v', hv', hg, hg1, hform, -, hle⟩ := hC _ hv hval
  have hgg : g ∈ gaugeGroup Y := ⟨hg, hg1⟩
  refine ⟨_, inv_mem_gaugeGroup hgg, ?_⟩
  obtain ⟨G, hG, hGn⟩ := exists_norm_eq_fieldNorm he (isSmoothField_gaugeField (he := he)
    (contMDiff_direction he u hu hu0) (inv_mem_gaugeGroup hgg) hx)
  have hvv : ∀ y, v' y = ((2 : ℝ) • (gaugeField he u (fun y => (g y)⁻¹) x).2 y,
      (gaugeField he u (fun y => (g y)⁻¹) x).1 y) := fun y => by
    have hg0 : ∀ y, g y ≠ 0 := fun y => norm_ne_zero_iff.1 (by simp [hg1 y])
    rw [hform]
    refine Prod.ext (spinorSMul_smul _ _ _ _) (funext fun i => ?_)
    have h6 := frameDeriv_fun_mul e i (hg.mdifferentiableAt (x := y) (by simp))
      ((inv_mem_gaugeGroup hgg).1.mdifferentiableAt (by simp))
    simp only [mul_inv_cancel₀ (hg0 _), frameDeriv_fun_const] at h6
    simp only [gaugeField, inv_inv, eq_neg_of_add_eq_zero_left h6.symm, Complex.neg_im]
    ring_nf
  rw [← hGn]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := (smoothJet he hv').1) (c := 2) ?_).trans
    (mul_le_mul_of_nonneg_left hle zero_le_two)
  filter_upwards [coeFn_smoothJet he hv', hG] with y h1 h2
  rw [h1, h2, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (sqrt_le_norm_pair _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (congrArg norm (hvv y)).symm.trans_le (norm_fst_le (v' y, fun i => frameDeriv e i v' y))

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] hu hu0 in
/-- The velocity of a path moved by a gauge transformation of `Y`. -/
theorem timeDeriv_gaugeField (g : Y → ℂ) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (t : ℝ) : timeDeriv 1 (fun t => gaugeField he u g (z t)) t =
      turnField he u g (timeDeriv 1 z t) := by
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · exact (hasDerivAt_pi.2 fun k => (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hz t y).1 k).sub_const
      (2 * ((g y)⁻¹ * frameDeriv e k g y).im)).deriv
  · exact ((hasDerivAt_timeDeriv hz t y).2.mul_const _).deriv

include he in
omit [T2Space Y] hu hu0 in
/-- A path of finite energy stays near each of its slices. -/
theorem fieldNorm_sub_le_sqrt {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {a b E : ℝ}
    (hE : ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : fieldNorm e 0 (z t - z s) ≤ 4 * (√(b - a) * √E) := by
  wlog hst : s ≤ t
  · refine (this he hz hE ht hs (le_of_not_ge hst)).trans' (le_of_eq ?_)
    rw [← neg_sub]
    generalize z s - z t = x
    simp [fieldNorm, derivNormSq]
  refine (fieldNorm_sub_le_integral he hz hst).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hc : Continuous fun τ => fieldNorm e 0 (timeDeriv 1 z τ) :=
    continuous_fieldNorm_family he (isSmoothFamily_timeDeriv hz 1) 0
  have h2 := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (Ioc s t)) (f := fun _ => 1)
    (g := fun τ => fieldNorm e 0 (timeDeriv 1 z τ)) (memLp_const 1)
    ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ((hc.pow 2).intervalIntegrable s t).1)
  simp only [one_mul, one_pow, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  exact h2.trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith [hs.1, ht.2])) (Real.sqrt_le_sqrt
    ((intervalIntegral.integral_mono_interval hs.1 hst ht.2 (ae_of_all _ fun τ => sq_nonneg _)
      ((hc.pow 2).intervalIntegrable _ _)).trans hE)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

variable {m : ℕ∞} {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : IsTameFamily he u m p)

include hp in
/-- **Trajectories of bounded energy are bounded in `L²` in a gauge of the slices.** -/
theorem IsTameFamily.exists_fieldNorm_gaugeField_le (E : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ, ∀ n z, IsFlowOn he u (p n) (Icc a b) z →
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E →
      ∃ g ∈ gaugeGroup Y, ∀ t ∈ Icc a b, fieldNorm e 0 (gaugeField he u g (z t)) ≤ C := by
  obtain ⟨B, hB⟩ := hp.linear_bound
  obtain ⟨K, hK0, hK⟩ := exists_sq_le_fieldInner he hu hu0 B
  obtain ⟨C, hC⟩ :=
    exists_fieldNorm_gaugeField_le_of_gradient he hu hu0 (K * (1 + √(E / (b - a))))
  refine ⟨√(2 * (4 * (√(b - a) * √E)) ^ 2 + 2 * C ^ 2), fun n z hz hE => ?_⟩
  obtain ⟨t₀, ht₀, h0⟩ := exists_mul_le_integral
    (continuous_fieldNorm_sq he (isSmoothFamily_timeDeriv hz.1 1) 0) hab.le
  have hx := isSmoothField_slice hz.1 t₀
  have h1 := (hK _ _ hx (isSmoothField_slice (hp.smooth n z hz.1) t₀) (hB n t₀ _ hx)).2
  have h2 : fieldNorm e 0 (gradient he u (fun _ => p n t₀ (z t₀)) (z t₀)) ≤ √(E / (b - a)) := by
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (sub_pos.2 hab)).2 (Eq.trans_le ?_ (h0.trans hE)))
    rw [hz.2 t₀ ht₀, show gradient he u (p n t₀) (z t₀) = gradient he u (fun _ => p n t₀ (z t₀))
      (z t₀) from rfl]
    simp [fieldNorm, derivNormSq]
  obtain ⟨g, hg, hgC⟩ := hC _ hx (h1.trans (by gcongr))
  have hw : IsSmoothFamily fun t => gaugeField he u g (z t) :=
    isSmoothFamily_gaugeField he hu hu0 hz.1 (contMDiff_family_of_point hg.1) fun _ => hg.2
  refine ⟨g, hg, fun t ht => Real.le_sqrt_of_sq_le ?_⟩
  have h3 := fieldNorm_zero_sq_le he (isSmoothField_slice hw t) (isSmoothField_slice hw t₀)
  have h4 := fieldNorm_sub_le_sqrt he hw (E := E) (by
    simpa only [timeDeriv_gaugeField he g hz.1, fieldNorm_zero_turnField hu0 hg] using hE) ht₀ ht
  refine h3.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    h4 2) zero_le_two) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hgC 2)
      zero_le_two))

end FurtherProofs.MonopoleKnot
