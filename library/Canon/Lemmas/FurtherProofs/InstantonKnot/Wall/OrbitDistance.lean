/-
The distance of the gauge orbits of connections near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.OrbitEstimate

/-!
# The distance of gauge orbits near the wall

Near the wall let two connections be sums of harmonic forms and of small forms in the slices through
them.  If a gauge transformation carries the first connection near to the second one, then their
harmonic forms are near to each other, and up to a constant rotation so are the small forms.

## Main definition

* `FurtherProofs.InstantonKnot.phaseForm c a`: constant rotations of one-forms.

## Main result

* `FurtherProofs.InstantonKnot.IsWallBound.exists_eLpNorm_sub_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The rotation of the part of a one-form in the line bundle. -/
def phaseForm {X : Type*} (c : Circle) (a : X → FormSpace) (x : X) : FormSpace :=
  WithLp.toLp 2 fun i => lineTurn c (a x i)

variable {r : ℝ} {a b f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
  {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}

theorem norm_phaseForm {X : Type*} (c : Circle) (a : X → FormSpace) (x : X) :
    ‖phaseForm c a x‖ = ‖a x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact congrArg sqrt (Finset.sum_congr rfl fun i _ => by
    rw [phaseForm, (lineTurn c).norm_map])

/-- A gauge transformation is constant to first order up to the difference of the connections. -/
private theorem deriv_eq (hv : v ∈ (wallLine r).toQuaternionBundle.gaugeGroup) {θ : ℝ × ℝ}
    (h : (wallLine r).toQuaternionBundle.gaugeTransform v (fun x => a x - wallForm θ x) =
      fun x => wallForm θ x + b x + f x)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (i : Fin 4) :
    (wallLine r).toQuaternionBundle.deriv i v x =
      v x * wallForm θ x i + wallForm θ x i * v x + (v x * (b x i + f x i) - a x i * v x) := by
  have h1 := congrArg (fun z : FormSpace => v x * z i) (congrFun h x)
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hv x
  simp only [QuaternionBundle.gaugeTransform_apply, mul_add, PiLp.add_apply, PiLp.sub_apply,
    mul_inv_cancel_left₀ h0, mul_assoc] at h1
  rw [eq_sub_of_add_eq' h1]
  noncomm_ring

/-- **Each gauge transformation** has a constant multiple whose part along the imaginary unit has
mean zero. -/
private theorem exists_circle (hv : v ∈ (wallLine r).toQuaternionBundle.gaugeGroup) :
    ∃ c : Circle, (fun x => ((c : ℂ) : ℍ[ℝ]) * v x) ∈ (wallLine r).toQuaternionBundle.gaugeGroup ∧
      ∫ x, (((c : ℂ) : ℍ[ℝ]) * v x).imI ∂(wallMetric r).volume = 0 ∧
      ∀ A, (wallLine r).toQuaternionBundle.gaugeTransform (fun x => ((c : ℂ) : ℍ[ℝ]) * v x)
        (phaseForm (c ^ 2) A) = (wallLine r).toQuaternionBundle.gaugeTransform v A := by
  have hf : Integrable (fun x => partOne (v x)) (wallMetric r).volume :=
    (MetricBundle.isSmooth_trivial.1 ((wallLine r).isParallel_partOne.isSmooth
      hv.1)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  set P := ∫ x, partOne (v x) ∂(wallMetric r).volume
  let c := Circle.exp (-P.arg)
  have hc : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => (c : ℂ) := contMDiff_const
  have hc' := (wallLine r).coe_mem_gaugeGroup hc
  refine ⟨c, mul_mem hc' hv, ?_, fun A => ?_⟩
  · have h1 (x) : (((c : ℂ) : ℍ[ℝ]) * v x).imI = ((c : ℂ) * partOne (v x)).im := by
      simp [partOne]
    simp_rw [h1]
    have h2 := integral_im (hf.const_mul (c : ℂ))
    refine h2.trans ?_
    rw [integral_const_mul]
    have h3 : (c : ℂ) * P = ‖P‖ := by
      rw [Circle.coe_exp]
      nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I P]
      rw [mul_left_comm, ← Complex.exp_add]
      simp
    exact (congrArg Complex.im h3).trans (Complex.ofReal_im _)
  · refine (QuaternionBundle.gaugeTransform_mul hc' hv _).trans (congrArg _ ?_)
    funext x
    refine PiLp.ext fun i => ?_
    rw [LineBundle.gaugeTransform_coe _ hc (ρ := 0) (fun i => ?_)]
    · have h1 : c⁻¹ ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel, one_pow]
      rw [phaseForm, lineTurn_lineTurn, h1]
      ext <;> simp [lineTurn_apply]
    · rw [frameDeriv_fun_const]
      simp

/-- Constant rotations keep the forms in the slices. -/
theorem isCoclosed_phaseForm (c : Circle) {θ : ℝ × ℝ}
    (ha : (wallLine r).toQuaternionBundle.IsCoclosed (wallForm θ) a) :
    (wallLine r).toQuaternionBundle.IsCoclosed (wallForm θ) (phaseForm c a) := by
  intro η hη
  have h1 : (wallLine r).toQuaternionBundle.IsTest fun x => lineTurn c⁻¹ (η x) :=
    ⟨((wallLine r).isParallel_lineTurn c⁻¹).isSmooth hη.isSmooth, .of_compactSpace _,
      fun x => hη.re_eq_zero x⟩
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (ha _ h1)
  show ⟪phaseForm c a x, _⟫ = ⟪a x, _⟫
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (wallLine r).toQuaternionBundle.deriv i (fun x => lineTurn c⁻¹ (η x)) x =
      lineTurn c⁻¹ ((wallLine r).toQuaternionBundle.deriv i η x) :=
    ((wallLine r).isParallel_lineTurn c⁻¹).deriv (hη.isSmooth.isDiffAt x) i
  have h3 (p : ℍ[ℝ]) : lineTurn c (lineTurn c⁻¹ p) = p := by
    rw [lineTurn_lineTurn, mul_inv_cancel]
    ext <;> simp [lineTurn_apply]
  have h4 : lineTurn c ⁅wallForm θ x i, lineTurn c⁻¹ (η x)⁆ = ⁅wallForm θ x i, η x⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, lineTurn_mul, lineTurn_mul, h3, wallForm_apply,
      map_smul, lineTurn_coe]
  rw [QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply,
    ← (lineTurn c).inner_map_map (a x i), h2, map_add, h3, h4]
  rfl

/-- The norms of three forms bound that of a fourth. -/
private theorem eLpNorm_le_of_norm_le {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {g a b f : X → V} {p : ℝ≥0∞} (hp : 1 ≤ p) (ha : MemLp a p μ)
    (hb : MemLp b p μ) (hf : MemLp f p μ) (h : ∀ x, ‖g x‖ ≤ ‖a x‖ + ‖b x‖ + ‖f x‖) :
    (eLpNorm g p μ).toReal ≤
      (eLpNorm a p μ).toReal + (eLpNorm b p μ).toReal + (eLpNorm f p μ).toReal := by
  have h1 : eLpNorm g p μ ≤ eLpNorm a p μ + eLpNorm b p μ + eLpNorm f p μ := by
    refine (eLpNorm_mono_real h).trans ((eLpNorm_add_le (ha.1.norm.add hb.1.norm) hf.1.norm
      hp).trans ?_)
    rw [eLpNorm_norm]
    refine add_le_add ((eLpNorm_add_le ha.1.norm hb.1.norm hp).trans_eq ?_) le_rfl
    rw [eLpNorm_norm, eLpNorm_norm]
  rw [← ENNReal.toReal_add ha.2.ne hb.2.ne, ← ENNReal.toReal_add
    (ENNReal.add_ne_top.2 ⟨ha.2.ne, hb.2.ne⟩) hf.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ha.2.ne, hb.2.ne⟩,
    hf.2.ne⟩) h1

/-- Constant rotations keep the connections. -/
theorem isConnection_phaseForm (c : Circle) (ha : (wallLine r).toQuaternionBundle.IsConnection a) :
    (wallLine r).toQuaternionBundle.IsConnection (phaseForm c a) :=
  ⟨((wallLine r).isParallel_lineTurn c).forms.isSmooth ha.1, fun x i => ha.2 x i⟩

/-- The harmonic forms are small in `L⁴` if the angles are small. -/
private theorem eLpNorm_four_wallForm_le (hr0 : 0 ≤ r) (hr : r ≤ 1) {ρ : EuclideanSpace ℝ (Fin 2)}
    {ε : ℝ} (hρ : ∀ i, |ρ i| ≤ ε) :
    (eLpNorm (wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0))) 4 (wallMetric r).volume).toReal ≤
      100 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hρ 0)
  have h0 : (wallMetric r).volume univ ≤ 10 := by
    have h1 : π / exp r ≤ π := div_le_self pi_pos.le (one_le_exp hr0)
    have h2 : (wallMetric r).volume.real univ ≤ 10 := by
      rw [volume_wallMetric]
      have := pi_lt_d2
      have h3 : 0 ≤ π / exp r := by positivity
      nlinarith
    exact (ENNReal.ofReal_le_ofReal h2).trans' (by rw [ofReal_measureReal]) |>.trans_eq (by simp)
  have h1 : exp r * √π ≤ 5 := by
    have h2 : √π ≤ 1.8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩
    have h3 : exp r ≤ 2.72 := (exp_le_exp.2 hr).trans (by linarith [exp_one_lt_d9])
    nlinarith [sqrt_nonneg π, exp_pos r]
  have h2 (x) : ‖wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x‖ ≤ 10 * ε := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have h3 : ‖wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x‖ ^ 2 =
        (exp r * √π) ^ 2 * (|ρ 0| ^ 2 + |ρ 1| ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, sq_abs, sq_abs]
      simp [wallForm_apply, norm_coeComplex, mul_pow, sq_abs]
      ring
    rw [h3]
    have h4 : (exp r * √π) ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h5 : |ρ 0| ^ 2 + |ρ 1| ^ 2 ≤ ε ^ 2 + ε ^ 2 :=
      add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hρ 0) 2)
        (pow_le_pow_left₀ (abs_nonneg _) (hρ 1) 2)
    refine (mul_le_mul h4 h5 (by positivity) (by norm_num)).trans ?_
    nlinarith [sq_nonneg ε]
  have h3 := eLpNorm_le_of_ae_bound (p := 4) (μ := (wallMetric r).volume) (.of_forall h2)
  have h4 : (wallMetric r).volume univ ^ (4 : ℝ≥0∞).toReal⁻¹ ≤ 10 := by
    calc (wallMetric r).volume univ ^ (4 : ℝ≥0∞).toReal⁻¹
      _ ≤ (10 : ℝ≥0∞) ^ (4 : ℝ≥0∞).toReal⁻¹ := by gcongr
      _ ≤ (10 : ℝ≥0∞) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 10 := ENNReal.rpow_one _
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (h3.trans ((mul_le_mul_left h4 _).trans_eq ?_))
  rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The angles and the norms of the harmonic forms in `L²`. -/
private theorem abs_le_eLpNorm_wallForm (r : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |ρ i| ≤ (eLpNorm (wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0))) 2
      (wallMetric r).volume).toReal := by
  have hθ : MemLp (wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0))) 2 (wallMetric r).volume := by
    simpa using (isConnection_wallForm r _).1.memLp_restrict 2 isCompact_univ
  have h1 := PropertyP.integral_sq_norm_eq hθ
  have h2 (x) : ‖wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x‖ ^ 2 =
      exp r ^ 2 * π * (ρ 0 ^ 2 + ρ 1 ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    simp [wallForm_apply, norm_coeComplex, mul_pow, sq_abs, sq_sqrt pi_pos.le]
    ring
  have h3 : (π / exp r) ^ 2 * (exp r ^ 2 * π * (ρ 0 ^ 2 + ρ 1 ^ 2)) =
      π ^ 3 * (ρ 0 ^ 2 + ρ 1 ^ 2) := by
    field_simp
  simp_rw [h2] at h1
  rw [integral_const, smul_eq_mul, volume_wallMetric, h3] at h1
  refine (abs_le_of_sq_le_sq' ?_ ENNReal.toReal_nonneg).2
  rw [← h1, sq_abs]
  have h4 : 1 ≤ π ^ 3 := one_le_pow₀ (by linarith [pi_gt_three])
  have h5 : ρ i ^ 2 ≤ ρ 0 ^ 2 + ρ 1 ^ 2 := by
    fin_cases i <;> simp [sq_nonneg]
  nlinarith [sq_nonneg (ρ 0), sq_nonneg (ρ 1)]

/-- Forms whose parts along the imaginary unit have mean zero are orthogonal to the harmonic
forms. -/
private theorem integral_inner_wallForm (ha : (wallLine r).toQuaternionBundle.IsConnection a)
    (ha0 : ∀ j : Fin 4, 2 ≤ j → ∫ x, (a x j).imI ∂(wallMetric r).volume = 0) (θ : ℝ × ℝ) :
    ∫ x, ⟪a x, wallForm θ x⟫ ∂(wallMetric r).volume = 0 := by
  have h1 (x) : ⟪a x, wallForm θ x⟫ = θ.1 * (a x 2).imI + θ.2 * (a x 3).imI := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [wallForm_apply, Quaternion.inner_def, mul_comm]
  have h2 (j : Fin 4) : Integrable (fun x => (a x j).imI) (wallMetric r).volume := by
    have ha2 : MemLp a 2 (wallMetric r).volume := by
      simpa using ha.1.memLp_restrict 2 isCompact_univ
    let ℓ : FormSpace →ₗ[ℝ] ℝ :=
      { toFun := fun a => (a j).imI
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (ℓ.toContinuousLinearMap.comp_memLp' ha2).integrable one_le_two
  simp_rw [h1]
  rw [integral_add ((h2 2).const_mul _) ((h2 3).const_mul _), integral_const_mul,
    integral_const_mul, ha0 2 le_rfl, ha0 3 (by decide), mul_zero, mul_zero, add_zero]

section Distance

variable {ρ : EuclideanSpace ℝ (Fin 2)}
  (ha : (wallLine r).toQuaternionBundle.IsConnection a)
  (hb : (wallLine r).toQuaternionBundle.IsConnection b)
  (hf : (wallLine r).toQuaternionBundle.IsConnection f)
include ha hb hf

/-- The forms bound the angles. -/
private theorem abs_le_add (hr : r ≤ 1) (hρ : ∀ i, |ρ i| ≤ 1 / 2)
    (hv : v ∈ (wallLine r).toQuaternionBundle.gaugeGroup)
    (h : (wallLine r).toQuaternionBundle.gaugeTransform v
      (fun x => a x - wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x) =
        fun x => wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x + b x + f x) (i : Fin 2) :
    |ρ i| ≤ (eLpNorm a 2 (wallMetric r).volume).toReal +
      (eLpNorm b 2 (wallMetric r).volume).toReal + (eLpNorm f 2 (wallMetric r).volume).toReal := by
  let g (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : FormSpace :=
    WithLp.toLp 2 fun i => v x * (b x i + f x i) - a x i * v x
  have ha2 : MemLp a 2 (wallMetric r).volume := by
    simpa using ha.1.memLp_restrict 2 isCompact_univ
  have hb2 : MemLp b 2 (wallMetric r).volume := by
    simpa using hb.1.memLp_restrict 2 isCompact_univ
  have hf2 : MemLp f 2 (wallMetric r).volume := by
    simpa using hf.1.memLp_restrict 2 isCompact_univ
  have hg0 : Continuous fun z : ℍ[ℝ] × FormSpace × FormSpace × FormSpace =>
      (WithLp.toLp 2 fun i => z.1 * (z.2.2.1 i + z.2.2.2 i) - z.2.1 i * z.1 : FormSpace) := by
    fun_prop
  have hg : StronglyMeasurable g := hg0.comp_stronglyMeasurable
    (hv.1.stronglyMeasurable.prodMk (ha.1.stronglyMeasurable.prodMk
      (hb.1.stronglyMeasurable.prodMk hf.1.stronglyMeasurable)))
  have hn (x) : ‖g x‖ ≤ ‖a x‖ + ‖b x‖ + ‖f x‖ := by
    have h1 : ‖(WithLp.toLp 2 fun i => v x * (b x i + f x i) : FormSpace)‖ = ‖b x + f x‖ := by
      simp [PiLp.norm_eq_of_L2, hv.2 x]
    have h2 : ‖(WithLp.toLp 2 fun i => a x i * v x : FormSpace)‖ = ‖a x‖ := by
      simp [PiLp.norm_eq_of_L2, hv.2 x]
    refine (norm_sub_le _ _).trans ((add_le_add h1.le h2.le).trans ?_)
    linarith [norm_add_le (b x) (f x)]
  have hg2 : MemLp g 2 (wallMetric r).volume :=
    ((ha2.norm.add hb2.norm).add hf2.norm).mono' hg.aestronglyMeasurable (.of_forall hn)
  have h1 := abs_le_of_deriv_eq hr hρ hv hg hg2 (fun x i => deriv_eq hv h x i) i
  rw [PropertyP.integral_sq_norm_eq hg2, sqrt_sq ENNReal.toReal_nonneg] at h1
  exact h1.trans (eLpNorm_le_of_norm_le one_le_two ha2 hb2 hf2 hn)

/-- **The distance of two orbits.**  The difference of two small forms, one of them rotated, and the
difference of the angles are bounded by the distance of the connections. -/
theorem IsWallBound.exists_eLpNorm_sub_le {K : ℝ≥0} (h : IsWallBound r K) (hr : r ≤ 1)
    (hr0 : 0 ≤ r) (hρ : ∀ i, |ρ i| ≤ 1 / 2)
    (hac : (wallLine r).toQuaternionBundle.IsCoclosed
      (wallForm (-(exp r * √π * ρ 1), exp r * √π * ρ 0)) a)
    (hbc : (wallLine r).toQuaternionBundle.IsCoclosed
      (wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0))) b)
    (ha0 : ∀ j : Fin 4, 2 ≤ j → ∫ x, (a x j).imI ∂(wallMetric r).volume = 0)
    (hb0 : ∀ j : Fin 4, 2 ≤ j → ∫ x, (b x j).imI ∂(wallMetric r).volume = 0)
    (hab : (wallLine r).toQuaternionBundle.IsGaugeEquivalent
      (fun x => a x - wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x)
      (fun x => wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x + b x + f x))
    {ε : ℝ} (hε : 100000 * (K + 2) ^ 2 * ε ≤ 1)
    (h2 : (eLpNorm a 2 (wallMetric r).volume).toReal + (eLpNorm b 2 (wallMetric r).volume).toReal +
      (eLpNorm f 2 (wallMetric r).volume).toReal ≤ ε)
    (h4 : (eLpNorm a 4 (wallMetric r).volume).toReal + (eLpNorm b 4 (wallMetric r).volume).toReal +
      (eLpNorm f 4 (wallMetric r).volume).toReal ≤ ε) :
    (∀ i, |ρ i| ≤ (eLpNorm f 2 (wallMetric r).volume).toReal) ∧ ∃ c : Circle,
      (eLpNorm (fun x => b x - phaseForm c a x) 2 (wallMetric r).volume).toReal ≤
        8 * (eLpNorm f 2 (wallMetric r).volume).toReal := by
  obtain ⟨v, hv, hab⟩ := hab
  have h5 := abs_le_add ha hb hf hr hρ hv hab
  have h6 := exists_circle hv
  obtain ⟨c, hc, hc0, hcA⟩ := h6
  have h7 := eLpNorm_four_wallForm_le hr0 hr (ε := ε) fun i => (h5 i).trans h2
  set θ : ℝ × ℝ := (exp r * √π * ρ 1, -(exp r * √π * ρ 0))
  have ha' := isConnection_phaseForm (c ^ 2) ha
  have hn (p : ℝ≥0∞) : eLpNorm (phaseForm (c ^ 2) a) p (wallMetric r).volume =
      eLpNorm a p (wallMetric r).volume :=
    eLpNorm_congr_norm_ae (.of_forall (norm_phaseForm _ a))
  have hε0 : 0 ≤ ε := le_trans (by positivity) h2
  have hm {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
      (hg : (wallLine r).toQuaternionBundle.IsConnection g) (p : ℝ≥0∞) :
      MemLp g p (wallMetric r).volume := by
    simpa using hg.1.memLp_restrict p isCompact_univ
  have hθ := isConnection_wallForm r θ
  have h8 := h.eLpNorm_le_of_gaugeTransform_eq ha' hb hf hc (θ := θ) ?_ hr
    (isCoclosed_phaseForm (c ^ 2) ?_) hbc (integral_inner_wallForm ha' ha0 θ)
    (integral_inner_wallForm hb hb0 θ) hc0 ?_ ?_
  · exact ⟨fun i => (abs_le_eLpNorm_wallForm r ρ i).trans h8.1, c ^ 2, h8.2⟩
  · refine (congrArg _ (funext fun x => ?_)).trans ((hcA _).trans hab)
    refine PiLp.ext fun i => ?_
    show lineTurn _ _ - _ = lineTurn _ _
    rw [PiLp.sub_apply, map_sub, wallForm_apply, map_smul, lineTurn_coe]
    exact congrArg (_ - ·) (wallForm_apply θ x i)
  · rwa [Prod.neg_mk, neg_neg]
  · rw [hn]
    have h9 : 2 * ((K : ℝ) + 1) * ε ≤ 1 / 100 := by nlinarith [K.coe_nonneg]
    refine le_trans ?_ h9
    gcongr
    linarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 (wallMetric r).volume)]
  · have h9 : (eLpNorm (fun x => phaseForm (c ^ 2) a x - wallForm θ x) 4
        (wallMetric r).volume).toReal ≤ (eLpNorm a 4 (wallMetric r).volume).toReal + 100 * ε := by
      have h12 := eLpNorm_le_of_norm_le (p := 4) (μ := (wallMetric r).volume) (b := wallForm θ)
        (f := fun _ => (0 : FormSpace)) (g := fun x => phaseForm (c ^ 2) a x - wallForm θ x)
        (by norm_num) (hm ha 4) (hm hθ 4) .zero fun x => by
          rw [norm_zero, add_zero, ← norm_phaseForm (c ^ 2) a x]
          exact norm_sub_le _ _
      rw [eLpNorm_zero', ENNReal.toReal_zero, add_zero] at h12
      exact h12.trans (by linarith)
    have h10 : (eLpNorm (fun x => wallForm θ x + b x + f x) 4 (wallMetric r).volume).toReal ≤
        100 * ε + (eLpNorm b 4 (wallMetric r).volume).toReal +
          (eLpNorm f 4 (wallMetric r).volume).toReal :=
      (eLpNorm_le_of_norm_le (by norm_num) (hm hθ 4) (hm hb 4) (hm hf 4)
        fun x => norm_add₃_le).trans (by linarith)
    have h11 : ((K : ℝ) + 2) ^ 2 * (201 * ε) ≤ 1 / 100 := by nlinarith [K.coe_nonneg]
    refine le_trans ?_ h11
    gcongr
    linarith

end Distance

end FurtherProofs.InstantonKnot
