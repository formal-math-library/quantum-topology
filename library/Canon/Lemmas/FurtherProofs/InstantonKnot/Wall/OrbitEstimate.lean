/-
The estimates for two connections on one orbit near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.CoclosedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SectionBounds

/-!
# Estimates for connections on one orbit

Near the wall let a gauge transformation carry the difference of a small form and a harmonic form to
the sum of the harmonic form, another small form and an error.  Both small forms are in the slices
through these harmonic forms.  If the part of the gauge transformation along the imaginary unit has
mean zero, then the error bounds the harmonic form and the difference of the small forms.

## Main result

* `FurtherProofs.InstantonKnot.IsWallBound.eLpNorm_le_of_gaugeTransform_eq`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Bounds

variable {X V : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {a b D Z : X → V} {φ : X → ℍ[ℝ]}

omit [InnerProductSpace ℝ V] in
/-- The product with the sum of two norms. -/
private theorem eLpNorm_mul_add_le (ha : AEStronglyMeasurable a ν) (hb : AEStronglyMeasurable b ν)
    (hφ : AEStronglyMeasurable φ ν) : eLpNorm (fun x => ‖φ x‖ * (‖a x‖ + ‖b x‖)) 2 ν ≤
      eLpNorm φ 4 ν * (eLpNorm a 4 ν + eLpNorm b 4 ν) := by
  have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  refine le_trans ?_ (mul_le_mul' le_rfl (PropertyP.eLpNorm_norm_add_norm_le (by norm_num) ha hb))
  have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (r := 2) (p := 4) (q := 4) (μ := ν)
    (g := fun x => ‖a x‖ + ‖b x‖) hφ (ha.norm.add hb.norm)
    (fun (v : ℍ[ℝ]) (w : ℝ) => ‖v‖ * w) 1 (ae_of_all _ fun x => by simp)
  rwa [ENNReal.coe_one, one_mul] at h2

/-- The estimates for two forms on one orbit, integrated. -/
private theorem sq_le_of_orbit (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) (hD : MemLp D 2 ν)
    (hZ : MemLp Z 2 ν) (hm : MemLp (fun x => ‖φ x‖ * (‖a x‖ + ‖b x‖)) 2 ν)
    (h1 : ∀ x, ‖b x - a x - Z x‖ ≤ 3 * (‖φ x‖ * (‖a x‖ + ‖b x‖)))
    (h2 : ∀ x, ‖D x‖ ^ 2 ≤ ⟪Z x, b x - a x⟫ + (‖φ x‖ * (‖a x‖ + ‖b x‖)) ^ 2 +
      ‖D x‖ * (‖φ x‖ * (‖a x‖ + ‖b x‖))) :
    (eLpNorm D 2 ν).toReal ^ 2 ≤ ∫ x, ⟪Z x, b x - a x⟫ ∂ν +
        (eLpNorm (fun x => ‖φ x‖ * (‖a x‖ + ‖b x‖)) 2 ν).toReal ^ 2 +
        (eLpNorm D 2 ν).toReal * (eLpNorm (fun x => ‖φ x‖ * (‖a x‖ + ‖b x‖)) 2 ν).toReal ∧
      (eLpNorm Z 2 ν).toReal ^ 2 ≤ ∫ x, ⟪Z x, b x - a x⟫ ∂ν +
        3 * ((eLpNorm Z 2 ν).toReal *
          (eLpNorm (fun x => ‖φ x‖ * (‖a x‖ + ‖b x‖)) 2 ν).toReal) := by
  set m : X → ℝ := fun x => ‖φ x‖ * (‖a x‖ + ‖b x‖)
  have hi : Integrable (fun x => ⟪Z x, b x - a x⟫) ν :=
    PropertyP.integrable_inner_of_memLp (g := fun x => b x - a x) hZ (hb.sub ha)
  constructor
  · have i2 : Integrable (fun x => ‖m x‖ ^ 2) ν := hm.norm.integrable_sq
    have i3 : Integrable (fun x => ‖D x‖ * m x) ν := hD.norm.integrable_mul hm
    have h3 := PropertyP.integral_mul_le_eLpNorm_mul hD.norm hm
    rw [eLpNorm_norm] at h3
    rw [← PropertyP.integral_sq_norm_eq hD, ← PropertyP.integral_sq_norm_eq hm]
    refine le_trans ?_ (add_le_add le_rfl h3)
    rw [add_assoc, ← integral_add i2 i3]
    refine (integral_mono hD.norm.integrable_sq (hi.add (i2.add i3)) fun x => ?_).trans_eq
      (integral_add hi (i2.add i3))
    have h4 := h2 x
    simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
    linarith
  · have h3 := PropertyP.integral_mul_le_eLpNorm_mul hZ.norm hm
    rw [eLpNorm_norm] at h3
    rw [← PropertyP.integral_sq_norm_eq hZ]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by norm_num)))
    have i2 : Integrable (fun x => 3 * (‖Z x‖ * m x)) ν :=
      (hZ.norm.integrable_mul hm).const_mul 3
    rw [← integral_const_mul]
    refine (integral_mono hZ.norm.integrable_sq (hi.add i2) fun x => ?_).trans_eq
      (integral_add hi i2)
    show ‖Z x‖ ^ 2 ≤ ⟪Z x, b x - a x⟫ + 3 * (‖Z x‖ * m x)
    have h4 : ‖Z x‖ ^ 2 = ⟪Z x, b x - a x⟫ - ⟪Z x, b x - a x - Z x⟫ := by
      rw [inner_sub_right (Z x) (b x - a x), real_inner_self_eq_norm_sq]
      ring
    have h5 := (abs_le.1 (abs_real_inner_le_norm (Z x) (b x - a x - Z x))).1
    have h6 := mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg (Z x))
    rw [h4]
    linarith

omit [InnerProductSpace ℝ V] in
/-- The norm of a multiple. -/
private theorem toReal_eLpNorm_mul_norm (g : X → V) {c : ℝ} (hc : 0 ≤ c) :
    (eLpNorm (fun x => c * ‖g x‖) 2 ν).toReal = c * (eLpNorm g 2 ν).toReal := by
  rw [show (fun x => c * ‖g x‖) = c • fun x => ‖g x‖ from rfl, eLpNorm_const_smul, eLpNorm_norm,
    ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hc]

omit [InnerProductSpace ℝ V] in
/-- The triangle inequality for four terms. -/
private theorem eLpNorm_le_of_norm_le {g θ f : X → V} {m : X → ℝ} (hm : MemLp m 2 ν)
    (hθ : MemLp θ 2 ν) (hf : MemLp f 2 ν) (hZ : MemLp Z 2 ν)
    (h : ∀ x, ‖g x‖ ≤ 3 * ‖m x‖ + 2 * ‖θ x‖ + ‖f x‖ + ‖Z x‖) :
    (eLpNorm g 2 ν).toReal ≤ 3 * (eLpNorm m 2 ν).toReal + 2 * (eLpNorm θ 2 ν).toReal +
      (eLpNorm f 2 ν).toReal + (eLpNorm Z 2 ν).toReal := by
  have h1 : MemLp (fun x => 3 * ‖m x‖) 2 ν := hm.norm.const_mul 3
  have h2 : MemLp (fun x => 2 * ‖θ x‖) 2 ν := hθ.norm.const_mul 2
  have h3 : eLpNorm g 2 ν ≤ eLpNorm (fun x => 3 * ‖m x‖) 2 ν + eLpNorm (fun x => 2 * ‖θ x‖) 2 ν +
      eLpNorm f 2 ν + eLpNorm Z 2 ν := by
    refine (eLpNorm_mono_real h).trans ?_
    refine (eLpNorm_add_le ((h1.1.add h2.1).add hf.1.norm) hZ.1.norm one_le_two).trans ?_
    rw [eLpNorm_norm]
    refine add_le_add ((eLpNorm_add_le (h1.1.add h2.1) hf.1.norm one_le_two).trans ?_) le_rfl
    rw [eLpNorm_norm]
    exact add_le_add (eLpNorm_add_le h1.1 h2.1 one_le_two) le_rfl
  refine (ENNReal.toReal_mono (by finiteness [h1.2.ne, h2.2.ne, hf.2.ne, hZ.2.ne]) h3).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness [h1.2.ne, h2.2.ne, hf.2.ne]) hZ.2.ne,
    ENNReal.toReal_add (by finiteness [h1.2.ne, h2.2.ne]) hf.2.ne,
    ENNReal.toReal_add h1.2.ne h2.2.ne, toReal_eLpNorm_mul_norm m (by norm_num),
    toReal_eLpNorm_mul_norm θ (by norm_num)]

/-- The estimates give bounds by `N`. -/
private theorem le_of_orbit {x y M N t J K α ζ Θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 ≤ M)
    (hN : 0 ≤ N) (ht : 0 ≤ t) (hα : 0 ≤ α) (h1 : x ^ 2 ≤ J + M ^ 2 + x * M)
    (h2 : y ^ 2 ≤ J + 3 * (y * M)) (h3 : M ≤ 1 / 100 * x) (h4 : J ≤ 2 * t * (α * ζ) + y * N)
    (h5 : ζ ≤ (K + 1) * x) (h6 : t ≤ 2 * Θ) (h7 : 2 * Θ ≤ N + 3 * M)
    (h8 : 2 * (K + 1) * α ≤ 1 / 100) : Θ ≤ N ∧ 3 * M + 2 * Θ + N + y ≤ 8 * N := by
  have h9 : J ≤ (N + 3 * M) * x / 100 + y * N := by
    refine h4.trans ?_
    have k1 : 2 * t * (α * ζ) ≤ 2 * t * (α * ((K + 1) * x)) := by gcongr
    have k2 : 2 * (K + 1) * α * (t * x) ≤ 1 / 100 * (t * x) := by gcongr
    have k3 : t * x ≤ (N + 3 * M) * x := by
      gcongr
      linarith
    linarith
  have k4 : x + y ≤ 5 * N := by
    by_contra! k5
    nlinarith [mul_nonneg hx hy, mul_nonneg hM hx, mul_nonneg hM hy, mul_nonneg hN hx,
      mul_nonneg hN hy, sq_nonneg (x - y)]
  constructor <;> linarith

end Bounds

/-- The norm of a harmonic form. -/
private theorem norm_wallForm_le (θ : ℝ × ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ‖wallForm θ x‖ ≤ |θ.1| + |θ.2| := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have h1 : ‖wallForm θ x‖ ^ 2 = θ.1 ^ 2 + θ.2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    simp [wallForm_apply, norm_coeComplex]
  rw [h1]
  nlinarith [abs_nonneg θ.1, abs_nonneg θ.2, sq_abs θ.1, sq_abs θ.2]

/-- The bracket of a section with a harmonic form. -/
private theorem norm_lie_le (θ : ℝ × ℝ) (p : ℍ[ℝ])
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ‖(WithLp.toLp 2 fun i => ⁅wallForm θ x i, p⁆ : FormSpace)‖ ≤ 2 * (|θ.1| + |θ.2|) * ‖p‖ := by
  refine le_trans (b := 2 * ‖wallForm θ x‖ * ‖p‖) ?_
    (by gcongr; exact norm_wallForm_le θ x)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  show ‖⁅wallForm θ x i, p⁆‖ ≤ _
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul]
  ring

variable {r : ℝ}

/-- The product of a form in the slice through a reducible connection with a derivative. -/
private theorem abs_integral_inner_le {θ : ℝ × ℝ}
    {b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hb : MemLp b 2 (wallMetric r).volume)
    (hbc : (wallLine r).toQuaternionBundle.IsCoclosed (wallForm θ) b)
    {ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hξ : (wallLine r).toQuaternionBundle.IsTest ξ) :
    |∫ x, ⟪b x, (wallLine r).toQuaternionBundle.covForm 0 ξ x⟫ ∂(wallMetric r).volume| ≤
      2 * (|θ.1| + |θ.2|) * ((eLpNorm b 2 (wallMetric r).volume).toReal *
        (eLpNorm ξ 2 (wallMetric r).volume).toReal) := by
  let c (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : FormSpace :=
    WithLp.toLp 2 fun i => ⁅wallForm θ x i, ξ x⁆
  have h1 (x) : (wallLine r).toQuaternionBundle.covForm (wallForm θ) ξ x =
      (wallLine r).toQuaternionBundle.covForm 0 ξ x + c x := by
    refine PiLp.ext fun i => ?_
    rw [PiLp.add_apply, QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply]
    simp [c, Ring.lie_def]
  have hξ2 := hξ.memLp (T := wallMetric r) 2
  have hD := hξ.memLp_covForm (A := 0) (fun _ _ => .zero) 2
  have hc : MemLp c 2 (wallMetric r).volume := by
    have h2 := (hξ.memLp_covForm (A := wallForm θ)
      (fun K hK => (isConnection_wallForm r θ).1.memLp_restrict ∞ hK) 2).sub hD
    have h3 : c = (wallLine r).toQuaternionBundle.covForm (wallForm θ) ξ -
        (wallLine r).toQuaternionBundle.covForm 0 ξ := funext fun x => by
      rw [Pi.sub_apply, h1, add_sub_cancel_left]
    rwa [h3]
  have h2 := hbc ξ hξ
  simp_rw [h1, inner_add_right] at h2
  rw [integral_add (PropertyP.integrable_inner_of_memLp hb hD)
    (PropertyP.integrable_inner_of_memLp hb hc)] at h2
  rw [eq_neg_of_add_eq_zero_left h2, abs_neg]
  have h3 := PropertyP.integral_mul_le_eLpNorm_mul hb.norm hξ2.norm
  rw [eLpNorm_norm, eLpNorm_norm] at h3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun x => ⟪b x, c x⟫)
    ((hb.norm.integrable_mul hξ2.norm).const_mul _)
    (.of_forall fun x => (abs_real_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (norm_lie_le θ (ξ x) x) (norm_nonneg _)).trans_eq ?_
  show _ = _ * (‖b x‖ * ‖ξ x‖)
  ring

variable {θ : ℝ × ℝ} {a b f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}

/-- The product of the difference of two connections with a derivative. -/
private theorem integral_inner_difference_le (ha : MemLp a 2 (wallMetric r).volume)
    (hb : MemLp b 2 (wallMetric r).volume) (hf : MemLp f 2 (wallMetric r).volume)
    (hac : (wallLine r).toQuaternionBundle.IsCoclosed (wallForm (-θ)) a)
    (hbc : (wallLine r).toQuaternionBundle.IsCoclosed (wallForm θ) b)
    {ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hξ : (wallLine r).toQuaternionBundle.IsTest ξ) :
    ∫ x, ⟪(wallLine r).toQuaternionBundle.covForm 0 ξ x,
        (wallForm θ x + b x + f x) - (a x - wallForm θ x)⟫ ∂(wallMetric r).volume ≤
      2 * (|θ.1| + |θ.2|) * (((eLpNorm a 2 (wallMetric r).volume).toReal +
        (eLpNorm b 2 (wallMetric r).volume).toReal) *
          (eLpNorm ξ 2 (wallMetric r).volume).toReal) +
      (eLpNorm ((wallLine r).toQuaternionBundle.covForm 0 ξ) 2 (wallMetric r).volume).toReal *
        (eLpNorm f 2 (wallMetric r).volume).toReal := by
  set Z := (wallLine r).toQuaternionBundle.covForm 0 ξ
  have hZ : MemLp Z 2 (wallMetric r).volume := hξ.memLp_covForm (A := 0) (fun _ _ => .zero) 2
  have hθ : MemLp (wallForm θ) 2 (wallMetric r).volume := by
    simpa using (isConnection_wallForm r θ).1.memLp_restrict 2 isCompact_univ
  have h1 := abs_le.1 (abs_integral_inner_le ha hac hξ)
  have h2 := abs_le.1 (abs_integral_inner_le hb hbc hξ)
  have h3 := isCoclosed_wallForm r θ ξ hξ
  have h4 := PropertyP.integral_mul_le_eLpNorm_mul hZ.norm hf.norm
  rw [eLpNorm_norm, eLpNorm_norm] at h4
  have i1 : Integrable (fun x => 2 * ⟪wallForm θ x, Z x⟫) (wallMetric r).volume :=
    (PropertyP.integrable_inner_of_memLp hθ hZ).const_mul 2
  have i2 := PropertyP.integrable_inner_of_memLp hb hZ
  have i3 := PropertyP.integrable_inner_of_memLp ha hZ
  have i4 : Integrable (fun x => ‖Z x‖ * ‖f x‖) (wallMetric r).volume :=
    hZ.norm.integrable_mul hf.norm
  have i5 : Integrable (fun x => 2 * ⟪wallForm θ x, Z x⟫ + ⟪b x, Z x⟫) (wallMetric r).volume :=
    i1.add i2
  have i6 : Integrable (fun x => 2 * ⟪wallForm θ x, Z x⟫ + ⟪b x, Z x⟫ - ⟪a x, Z x⟫)
    (wallMetric r).volume := i5.sub i3
  refine (integral_mono (PropertyP.integrable_inner_of_memLp hZ (((hθ.add hb).add hf).sub
    (ha.sub hθ))) (i6.add i4) fun x => ?_).trans ((integral_add i6 i4).trans_le ?_)
  · show ⟪Z x, (wallForm θ x + b x + f x) - (a x - wallForm θ x)⟫ ≤
      2 * ⟪wallForm θ x, Z x⟫ + ⟪b x, Z x⟫ - ⟪a x, Z x⟫ + ‖Z x‖ * ‖f x‖
    have h5 := real_inner_le_norm (Z x) (f x)
    simp only [inner_add_right, inner_sub_right, real_inner_comm (Z x) (wallForm θ x),
      real_inner_comm (Z x) (a x), real_inner_comm (Z x) (b x)]
    linarith
  · rw [integral_sub i5 i3, integral_add i1 i2, integral_const_mul, h3]
    rw [Prod.fst_neg, Prod.snd_neg, abs_neg, abs_neg] at h1
    linarith

/-- The size of the harmonic part of the difference of two connections. -/
private theorem two_mul_eLpNorm_wallForm_le (ha : MemLp a 2 (wallMetric r).volume)
    (hb : MemLp b 2 (wallMetric r).volume) (hf : MemLp f 2 (wallMetric r).volume)
    (ha0 : ∫ x, ⟪a x, wallForm θ x⟫ ∂(wallMetric r).volume = 0)
    (hb0 : ∫ x, ⟪b x, wallForm θ x⟫ ∂(wallMetric r).volume = 0)
    {Z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hZ : MemLp Z 2 (wallMetric r).volume)
    (hZ0 : ∫ x, ⟪wallForm θ x, Z x⟫ ∂(wallMetric r).volume = 0)
    {m : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℝ}
    (hm : MemLp m 2 (wallMetric r).volume)
    (h : ∀ x, ‖(wallForm θ x + b x + f x) - (a x - wallForm θ x) - Z x‖ ≤ 3 * m x) :
    2 * (eLpNorm (wallForm θ) 2 (wallMetric r).volume).toReal ≤
      (eLpNorm f 2 (wallMetric r).volume).toReal +
        3 * (eLpNorm m 2 (wallMetric r).volume).toReal := by
  have hθ : MemLp (wallForm θ) 2 (wallMetric r).volume := by
    simpa using (isConnection_wallForm r θ).1.memLp_restrict 2 isCompact_univ
  have h1 := PropertyP.integral_mul_le_eLpNorm_mul hθ.norm hf.norm
  have h2 := PropertyP.integral_mul_le_eLpNorm_mul hθ.norm hm
  rw [eLpNorm_norm] at h1 h2
  rw [eLpNorm_norm] at h1
  have i1 := PropertyP.integrable_inner_of_memLp ha hθ
  have i2 := PropertyP.integrable_inner_of_memLp hb hθ
  have i3 := PropertyP.integrable_inner_of_memLp hθ hZ
  have i4 : Integrable (fun x => ‖wallForm θ x‖ * ‖f x‖) (wallMetric r).volume :=
    hθ.norm.integrable_mul hf.norm
  have i5 : Integrable (fun x => ‖wallForm θ x‖ * m x) (wallMetric r).volume :=
    hθ.norm.integrable_mul hm
  have i6 : Integrable (fun x => ‖wallForm θ x‖ * ‖f x‖ + 3 * (‖wallForm θ x‖ * m x))
    (wallMetric r).volume := i4.add (i5.const_mul 3)
  have i7 : Integrable (fun x => ⟪a x, wallForm θ x⟫ - ⟪b x, wallForm θ x⟫)
    (wallMetric r).volume := i1.sub i2
  have i8 : Integrable (fun x => ⟪a x, wallForm θ x⟫ - ⟪b x, wallForm θ x⟫ + ⟪wallForm θ x, Z x⟫)
    (wallMetric r).volume := i7.add i3
  have h3 : 2 * (eLpNorm (wallForm θ) 2 (wallMetric r).volume).toReal ^ 2 ≤
      ∫ x, (‖wallForm θ x‖ * ‖f x‖ + 3 * (‖wallForm θ x‖ * m x)) ∂(wallMetric r).volume := by
    rw [← PropertyP.integral_sq_norm_eq hθ, ← integral_const_mul]
    refine (integral_mono (hθ.norm.integrable_sq.const_mul 2) (i6.add i8) fun x => ?_).trans_eq
      ((integral_add i6 i8).trans ?_)
    · show 2 * ‖wallForm θ x‖ ^ 2 ≤ ‖wallForm θ x‖ * ‖f x‖ + 3 * (‖wallForm θ x‖ * m x) +
        (⟪a x, wallForm θ x⟫ - ⟪b x, wallForm θ x⟫ + ⟪wallForm θ x, Z x⟫)
      have h4 := (real_inner_le_norm (wallForm θ x) _).trans
        (mul_le_mul_of_nonneg_left (h x) (norm_nonneg (wallForm θ x)))
      have h5 := (abs_le.1 (abs_real_inner_le_norm (wallForm θ x) (f x))).1
      simp only [inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq] at h4
      rw [real_inner_comm (wallForm θ x) (a x), real_inner_comm (wallForm θ x) (b x)]
      linarith
    · rw [integral_add i7 i3, integral_sub i1 i2, ha0, hb0, hZ0]
      simp
  rw [integral_add i4 (i5.const_mul 3), integral_const_mul] at h3
  have h4 := ENNReal.toReal_nonneg (a := eLpNorm (wallForm θ) 2 (wallMetric r).volume)
  have h5 := ENNReal.toReal_nonneg (a := eLpNorm f 2 (wallMetric r).volume)
  have h6 := ENNReal.toReal_nonneg (a := eLpNorm m 2 (wallMetric r).volume)
  obtain h7 | h7 := h4.eq_or_lt
  · rw [← h7]
    linarith
  · refine le_of_mul_le_mul_left (a := (eLpNorm (wallForm θ) 2 (wallMetric r).volume).toReal) ?_ h7
    linarith

/-- The imaginary part of a gauge transformation and its product with the real part. -/
private theorem isTest_im {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hv : v ∈ (wallLine r).toQuaternionBundle.gaugeGroup) :
    (wallLine r).toQuaternionBundle.IsTest (fun x => (v x).im) ∧
      (wallLine r).toQuaternionBundle.IsTest (fun x => (v x).re • (v x).im) ∧
      (eLpNorm (fun x => (v x).re • (v x).im) 2 (wallMetric r).volume).toReal ≤
        (eLpNorm (fun x => (v x).im) 2 (wallMetric r).volume).toReal := by
  have h1 : (wallLine r).toQuaternionBundle.IsTest (fun x => (v x).im) :=
    ⟨(wallLine r).toQuaternionBundle.isParallel_im.isSmooth hv.1, .of_compactSpace _, fun x => rfl⟩
  have h2 := MetricBundle.isSmooth_trivial.1
    ((wallLine r).toQuaternionBundle.isParallel_re.isSmooth hv.1)
  refine ⟨h1, ⟨h1.isSmooth.smul ?_, .of_compactSpace _, fun x => by simp⟩,
    ENNReal.toReal_mono (h1.memLp 2).2.ne (eLpNorm_mono fun x => ?_)⟩
  · simpa [Quaternion.inner_def] using h2
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((PropertyP.abs_re_le_norm _).trans (hv.2 x).le)

/-- The angles and the norm of a harmonic form. -/
private theorem abs_add_abs_le (hr : r ≤ 1) (θ : ℝ × ℝ) :
    |θ.1| + |θ.2| ≤ 2 * (eLpNorm (wallForm θ) 2 (wallMetric r).volume).toReal := by
  have hθ : MemLp (wallForm θ) 2 (wallMetric r).volume := by
    simpa using (isConnection_wallForm r θ).1.memLp_restrict 2 isCompact_univ
  have h1 := PropertyP.integral_sq_norm_eq hθ
  have h2 (x) : ‖wallForm θ x‖ ^ 2 = θ.1 ^ 2 + θ.2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    simp [wallForm_apply, norm_coeComplex]
  simp_rw [h2] at h1
  rw [integral_const, smul_eq_mul, volume_wallMetric] at h1
  have h3 : 1 ≤ π / exp r := by
    rw [le_div_iff₀ (exp_pos r), one_mul]
    linarith [exp_le_exp.2 hr, exp_one_lt_d9, pi_gt_three]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, ← h1]
  nlinarith [abs_nonneg θ.1, abs_nonneg θ.2, sq_abs θ.1, sq_abs θ.2, sq_nonneg (|θ.1| - |θ.2|),
    one_le_pow₀ h3 (n := 2), sq_nonneg θ.1, sq_nonneg θ.2]

section Distance

variable {K : ℝ≥0}
  (ha : (wallLine r).toQuaternionBundle.IsConnection a)
  (hb : (wallLine r).toQuaternionBundle.IsConnection b)
  (hf : (wallLine r).toQuaternionBundle.IsConnection f)
  {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
  (hv : v ∈ (wallLine r).toQuaternionBundle.gaugeGroup)
  (hab : (wallLine r).toQuaternionBundle.gaugeTransform v (fun x => a x - wallForm θ x) =
    fun x => wallForm θ x + b x + f x)
include ha hb hf hv hab

/-- The estimates at each point. -/
private theorem orbit_estimates (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ‖(wallForm θ x + b x + f x) - (a x - wallForm θ x) -
        (wallLine r).toQuaternionBundle.covForm 0 (fun y => (v y).re • (v y).im) x‖ ≤
      3 * (‖(v x).im‖ * (‖a x - wallForm θ x‖ + ‖wallForm θ x + b x + f x‖)) ∧
    ‖(wallLine r).toQuaternionBundle.covForm 0 (fun y => (v y).im) x‖ ^ 2 ≤
      ⟪(wallLine r).toQuaternionBundle.covForm 0 (fun y => (v y).re • (v y).im) x,
        (wallForm θ x + b x + f x) - (a x - wallForm θ x)⟫ +
      (‖(v x).im‖ * (‖a x - wallForm θ x‖ + ‖wallForm θ x + b x + f x‖)) ^ 2 +
      ‖(wallLine r).toQuaternionBundle.covForm 0 (fun y => (v y).im) x‖ *
        (‖(v x).im‖ * (‖a x - wallForm θ x‖ + ‖wallForm θ x + b x + f x‖)) := by
  have hθ := isConnection_wallForm r θ
  have h1 := QuaternionBundle.slice_estimates (F := (wallLine r).toQuaternionBundle) (A := 0)
    (a := fun x => a x - wallForm θ x) (b := fun x => wallForm θ x + b x + f x) (x := x)
    (hv.1.isDiffAt x) (hv.2 x) (fun i => by simp [ha.2 x i, hθ.2 x i])
    (fun i => by simp [hb.2 x i, hf.2 x i, hθ.2 x i]) (by
      rw [zero_add, hab]
      exact (zero_add _).symm)
  exact ⟨h1.1, h1.2.1⟩

omit hab in
/-- The product of the imaginary part with the two forms. -/
private theorem memLp_product (h : IsWallBound r K)
    (hv0 : ∫ x, (v x).imI ∂(wallMetric r).volume = 0)
    (h4 : (K + 2) ^ 2 * ((eLpNorm (fun x => a x - wallForm θ x) 4 (wallMetric r).volume).toReal +
      (eLpNorm (fun x => wallForm θ x + b x + f x) 4 (wallMetric r).volume).toReal) ≤ 1 / 100) :
    MemLp (fun x => ‖(v x).im‖ * (‖a x - wallForm θ x‖ + ‖wallForm θ x + b x + f x‖)) 2
      (wallMetric r).volume ∧
    (eLpNorm (fun x => ‖(v x).im‖ * (‖a x - wallForm θ x‖ + ‖wallForm θ x + b x + f x‖)) 2
      (wallMetric r).volume).toReal ≤ 1 / 100 * (eLpNorm ((wallLine r).toQuaternionBundle.covForm 0
        fun x => (v x).im) 2 (wallMetric r).volume).toReal := by
  have hA : MemLp (fun x => a x - wallForm θ x) 4 (wallMetric r).volume := by
    simpa using (ha.1.sub (isConnection_wallForm r θ).1).memLp_restrict 4 isCompact_univ
  have hB : MemLp (fun x => wallForm θ x + b x + f x) 4 (wallMetric r).volume := by
    simpa using (((isConnection_wallForm r θ).1.add hb.1).add hf.1).memLp_restrict 4 isCompact_univ
  obtain ⟨h1, -, -⟩ := isTest_im hv
  have h2 := eLpNorm_mul_add_le hA.1 hB.1 (h1.memLp (T := wallMetric r) 4).1
  have h3 := h.eLpNorm_four_le h1 hv0
  have h5 : eLpNorm (fun x => (v x).im) 4 (wallMetric r).volume *
      (eLpNorm (fun x => a x - wallForm θ x) 4 (wallMetric r).volume +
        eLpNorm (fun x => wallForm θ x + b x + f x) 4 (wallMetric r).volume) ≠ ⊤ :=
    ENNReal.mul_ne_top (h1.memLp 4).2.ne (ENNReal.add_ne_top.2 ⟨hA.2.ne, hB.2.ne⟩)
  refine ⟨⟨(h1.memLp (T := wallMetric r) 4).1.norm.mul (hA.1.norm.add hB.1.norm),
    h2.trans_lt h5.lt_top⟩, (ENNReal.toReal_mono h5 h2).trans ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hA.2.ne hB.2.ne]
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h4 ENNReal.toReal_nonneg

/-- **The distance of two orbits**, for a gauge transformation whose part along the imaginary unit
has mean zero. -/
theorem IsWallBound.eLpNorm_le_of_gaugeTransform_eq (h : IsWallBound r K) (hr : r ≤ 1)
    (hac : (wallLine r).toQuaternionBundle.IsCoclosed (wallForm (-θ)) a)
    (hbc : (wallLine r).toQuaternionBundle.IsCoclosed (wallForm θ) b)
    (ha0 : ∫ x, ⟪a x, wallForm θ x⟫ ∂(wallMetric r).volume = 0)
    (hb0 : ∫ x, ⟪b x, wallForm θ x⟫ ∂(wallMetric r).volume = 0)
    (hv0 : ∫ x, (v x).imI ∂(wallMetric r).volume = 0)
    (h2 : 2 * (K + 1) * ((eLpNorm a 2 (wallMetric r).volume).toReal +
      (eLpNorm b 2 (wallMetric r).volume).toReal) ≤ 1 / 100)
    (h4 : (K + 2) ^ 2 * ((eLpNorm (fun x => a x - wallForm θ x) 4 (wallMetric r).volume).toReal +
      (eLpNorm (fun x => wallForm θ x + b x + f x) 4 (wallMetric r).volume).toReal) ≤ 1 / 100) :
    (eLpNorm (wallForm θ) 2 (wallMetric r).volume).toReal ≤
        (eLpNorm f 2 (wallMetric r).volume).toReal ∧
      (eLpNorm (fun x => b x - a x) 2 (wallMetric r).volume).toReal ≤
        8 * (eLpNorm f 2 (wallMetric r).volume).toReal := by
  have hθ2 : MemLp (wallForm θ) 2 (wallMetric r).volume := by
    simpa using (isConnection_wallForm r θ).1.memLp_restrict 2 isCompact_univ
  have ha2 : MemLp a 2 (wallMetric r).volume := by
    simpa using ha.1.memLp_restrict 2 isCompact_univ
  have hb2 : MemLp b 2 (wallMetric r).volume := by
    simpa using hb.1.memLp_restrict 2 isCompact_univ
  have hf2 : MemLp f 2 (wallMetric r).volume := by
    simpa using hf.1.memLp_restrict 2 isCompact_univ
  have hA : MemLp (fun x => a x - wallForm θ x) 2 (wallMetric r).volume := ha2.sub hθ2
  have hB : MemLp (fun x => wallForm θ x + b x + f x) 2 (wallMetric r).volume :=
    (hθ2.add hb2).add hf2
  obtain ⟨t1, t2, t3⟩ := isTest_im hv
  obtain ⟨hm, hm'⟩ := memLp_product ha hb hf hv h hv0 h4
  have e := orbit_estimates ha hb hf hv hab
  have hD := t1.memLp_covForm (T := wallMetric r) (A := 0) (fun _ _ => .zero) 2
  have hZ := t2.memLp_covForm (T := wallMetric r) (A := 0) (fun _ _ => .zero) 2
  have q := sq_le_of_orbit hA hB hD hZ hm (fun x => (e x).1) fun x => (e x).2
  have j := integral_inner_difference_le ha2 hb2 hf2 hac hbc t2
  have p := t3.trans (h.eLpNorm_two_le t1 hv0)
  have w := two_mul_eLpNorm_wallForm_le ha2 hb2 hf2 ha0 hb0 hZ (isCoclosed_wallForm r θ _ t2) hm
    fun x => (e x).1
  have s := abs_add_abs_le hr θ
  set x := (eLpNorm ((wallLine r).toQuaternionBundle.covForm 0 fun x => (v x).im) 2
    (wallMetric r).volume).toReal
  set y := (eLpNorm ((wallLine r).toQuaternionBundle.covForm 0 fun x => (v x).re • (v x).im) 2
    (wallMetric r).volume).toReal
  set N := (eLpNorm f 2 (wallMetric r).volume).toReal
  set M := (eLpNorm (fun x => ‖(v x).im‖ * (‖a x - wallForm θ x‖ +
    ‖wallForm θ x + b x + f x‖)) 2 (wallMetric r).volume).toReal
  have l := le_of_orbit (x := x) (y := y) (M := M) (N := N) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg) q.1 q.2 hm' j p s w h2
  refine ⟨l.1, (eLpNorm_le_of_norm_le hm hθ2 hf2 hZ fun x => ?_).trans l.2⟩
  have k1 := norm_nonneg (v x).im
  have k2 := (e x).1
  rw [Real.norm_of_nonneg (by positivity)]
  have k3 : b x - a x = ((wallForm θ x + b x + f x) - (a x - wallForm θ x) -
      (wallLine r).toQuaternionBundle.covForm 0 (fun y => (v y).re • (v y).im) x) -
        (2 : ℝ) • wallForm θ x - f x +
        (wallLine r).toQuaternionBundle.covForm 0 (fun y => (v y).re • (v y).im) x := by
    rw [two_smul]
    abel
  have k4 : ‖(2 : ℝ) • wallForm θ x‖ = 2 * ‖wallForm θ x‖ := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  rw [k3]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add k2 k4.le)) le_rfl)) le_rfl)

end Distance

end FurtherProofs.InstantonKnot
