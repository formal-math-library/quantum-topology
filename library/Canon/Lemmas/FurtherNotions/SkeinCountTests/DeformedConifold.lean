/-
The cotangent bundle of the three-sphere as a smoothing of the quadric cone.
-/
import Canon.Lemmas.Geometry.Conifold.Basic

/-!
# The deformed conifold

For `ε > 0` the quadric `{∑ zₖ² = ε}` of `ℂ⁴` is the cotangent bundle of the three-sphere, by the
symplectic diffeomorphism `(q, p) ↦ f q - i p / f`, where `f² = (ε + √(ε² + 4|p|²)) / 2`.  For
`ε → 0` it becomes the conifold transition, followed by the collapse onto the cone.

## Main definitions

* `FurtherNotions.SkeinCountTests.deformedPoint`: the diffeomorphism.
* `FurtherNotions.SkeinCountTests.deformedInverse`: its inverse.

## Main results

* `FurtherNotions.SkeinCountTests.bijOn_deformedPoint`, `contDiff_deformedPoint`,
  `contDiffAt_deformedInverse`: it is a diffeomorphism.
* `FurtherNotions.SkeinCountTests.sum_fderiv_deformedPoint`: it is symplectic.
* `FurtherNotions.SkeinCountTests.tendsto_deformedPoint`: its limit is the conifold transition.
-/

open Set ConifoldTransition Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FurtherNotions.SkeinCountTests

/-- The factor `f` of the base point. -/
def stretch (ε : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  √((ε + √(ε ^ 2 + 4 * ‖p‖ ^ 2)) / 2)

/-- The point `f q - i p / f` of the quadric. -/
def deformedPoint (ε : ℝ) (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    ℂ :=
  ⟨stretch ε a.2 * a.1 k, -(a.2 k / stretch ε a.2)⟩

/-- The real part of a vector. -/
def realPart (z : Fin 4 → ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k => (z k).re

/-- The imaginary part of a vector. -/
def imagPart (z : Fin 4 → ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k => (z k).im

/-- The covector of a point `x + i y` of the quadric: `(x / |x|, -|x| y)`. -/
def deformedInverse (z : Fin 4 → ℂ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (‖realPart z‖⁻¹ • realPart z, -(‖realPart z‖ • imagPart z))

variable {ε : ℝ}

/-- The factor is positive. -/
theorem stretch_pos (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin 4)) : 0 < stretch ε p := by
  unfold stretch
  positivity

/-- On the cone the factor is `√|p|`. -/
theorem stretch_zero (p : EuclideanSpace ℝ (Fin 4)) : stretch 0 p = √‖p‖ := by
  have h : √(0 ^ 2 + 4 * ‖p‖ ^ 2) = 2 * ‖p‖ := by
    rw [show (0 : ℝ) ^ 2 + 4 * ‖p‖ ^ 2 = (2 * ‖p‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [stretch, h, zero_add, mul_div_cancel_left₀ _ two_ne_zero]

/-- The equation of the factor. -/
theorem stretch_sq_sub (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin 4)) :
    stretch ε p ^ 2 - ‖p‖ ^ 2 / stretch ε p ^ 2 = ε := by
  have h : stretch ε p ^ 2 = (ε + √(ε ^ 2 + 4 * ‖p‖ ^ 2)) / 2 := Real.sq_sqrt (by positivity)
  have h' := Real.sq_sqrt (by positivity : 0 ≤ ε ^ 2 + 4 * ‖p‖ ^ 2)
  have hp := stretch_pos hε p
  field_simp
  rw [show stretch ε p ^ 4 = (stretch ε p ^ 2) ^ 2 by ring, h]
  linear_combination h' / 4

/-- The factor is determined by its equation. -/
theorem stretch_eq (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 4)} {r : ℝ} (hr : 0 < r)
    (h : r ^ 2 - ‖p‖ ^ 2 / r ^ 2 = ε) : stretch ε p = r := by
  have h1 := stretch_sq_sub hε p
  have hp := stretch_pos hε p
  have h2 : (stretch ε p ^ 2 - r ^ 2) * (1 + ‖p‖ ^ 2 / (stretch ε p ^ 2 * r ^ 2)) = 0 := by
    have := h1.trans h.symm
    field_simp at this ⊢
    linear_combination this
  have h3 := (mul_eq_zero.1 h2).resolve_right (by positivity)
  exact (pow_left_inj₀ hp.le hr.le two_ne_zero).1 (sub_eq_zero.1 h3)

/-- The quadric in real coordinates. -/
theorem sum_sq_eq_iff {z : Fin 4 → ℂ} : ∑ k, z k ^ 2 = (ε : ℂ) ↔
    ‖realPart z‖ ^ 2 - ‖imagPart z‖ ^ 2 = ε ∧ ⟪realPart z, imagPart z⟫ = 0 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Complex.ext_iff]
  simp only [realPart, imagPart, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_four, Complex.add_re, Complex.add_im, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linarith, fun h => by linarith⟩

/-- The real part of a point of the quadric. -/
theorem realPart_deformedPoint (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    realPart (deformedPoint ε a) = stretch ε a.2 • a.1 := rfl

/-- The imaginary part of a point of the quadric. -/
theorem imagPart_deformedPoint (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    imagPart (deformedPoint ε a) = -((stretch ε a.2)⁻¹ • a.2) := by
  ext k
  simp [imagPart, deformedPoint, div_eq_inv_mul]

/-- The covectors go to the quadric. -/
theorem sum_sq_deformedPoint (hε : 0 < ε) {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) : ∑ k, deformedPoint ε a k ^ 2 = (ε : ℂ) := by
  have hf := stretch_pos hε a.2
  rw [sum_sq_eq_iff, realPart_deformedPoint, imagPart_deformedPoint, norm_neg, norm_smul, norm_smul,
    ha.1, inner_neg_right, inner_smul_left, inner_smul_right, ha.2]
  refine ⟨Eq.trans ?_ (stretch_sq_sub hε a.2), by simp⟩
  rw [norm_inv, Real.norm_of_nonneg hf.le]
  ring

/-- The real part of a point of the quadric does not vanish. -/
theorem realPart_pos (hε : 0 < ε) {z : Fin 4 → ℂ} (hz : ∑ k, z k ^ 2 = (ε : ℂ)) :
    0 < ‖realPart z‖ := by
  have := (sum_sq_eq_iff.1 hz).1
  refine (norm_nonneg _).lt_of_ne fun h => ?_
  rw [← h] at this
  nlinarith [sq_nonneg ‖imagPart z‖]

/-- The points of the quadric go to covectors of the sphere. -/
theorem deformedInverse_mem (hε : 0 < ε) {z : Fin 4 → ℂ} (hz : ∑ k, z k ^ 2 = (ε : ℂ)) :
    deformedInverse z ∈ cotangentSphere := by
  have h := realPart_pos hε hz
  refine ⟨by simp [deformedInverse, norm_smul, h.ne'], ?_⟩
  simp [deformedInverse, inner_smul_left, inner_smul_right, (sum_sq_eq_iff.1 hz).2]

/-- The inverse on covectors. -/
theorem deformedInverse_deformedPoint (hε : 0 < ε)
    {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere) :
    deformedInverse (deformedPoint ε a) = a := by
  have hf := stretch_pos hε a.2
  have hn : ‖stretch ε a.2 • a.1‖ = stretch ε a.2 := by
    rw [norm_smul, ha.1, mul_one, Real.norm_of_nonneg hf.le]
  rw [deformedInverse, realPart_deformedPoint, imagPart_deformedPoint, hn, smul_neg, neg_neg,
    smul_smul, smul_smul, inv_mul_cancel₀ hf.ne', mul_inv_cancel₀ hf.ne', one_smul, one_smul]

/-- The inverse on points of the quadric. -/
theorem deformedPoint_deformedInverse (hε : 0 < ε) {z : Fin 4 → ℂ}
    (hz : ∑ k, z k ^ 2 = (ε : ℂ)) : deformedPoint ε (deformedInverse z) = z := by
  have hr := realPart_pos hε hz
  have hf : stretch ε (deformedInverse z).2 = ‖realPart z‖ := by
    refine stretch_eq hε hr ?_
    rw [← (sum_sq_eq_iff.1 hz).1, deformedInverse, norm_neg, norm_smul, norm_norm]
    field_simp
  funext k
  refine Complex.ext ?_ ?_
  · show stretch ε (deformedInverse z).2 * (‖realPart z‖⁻¹ * (z k).re) = _
    rw [hf, mul_inv_cancel_left₀ hr.ne']
  · show -(-(‖realPart z‖ * (z k).im) / stretch ε (deformedInverse z).2) = _
    rw [hf, neg_div, neg_neg, mul_div_cancel_left₀ _ hr.ne']

/-- **The quadric is the cotangent bundle of the sphere.** -/
theorem bijOn_deformedPoint (hε : 0 < ε) :
    BijOn (deformedPoint ε) cotangentSphere {z | ∑ k, z k ^ 2 = (ε : ℂ)} :=
  InvOn.bijOn ⟨fun _ ha => deformedInverse_deformedPoint hε ha,
    fun _ hz => deformedPoint_deformedInverse hε hz⟩ (fun _ ha => sum_sq_deformedPoint hε ha)
    fun _ hz => deformedInverse_mem hε hz

/-- The factor is smooth. -/
theorem contDiff_stretch (hε : 0 < ε) : ContDiff ℝ ∞ (stretch ε) := by
  refine ContDiff.sqrt ?_ fun p => by positivity
  refine (contDiff_const.add (ContDiff.sqrt (contDiff_const.add
    (contDiff_const.mul (contDiff_norm_sq ℝ))) fun p => by positivity)).div_const 2

/-- The diffeomorphism is smooth. -/
theorem contDiff_deformedPoint (hε : 0 < ε) : ContDiff ℝ ∞ (deformedPoint ε) := by
  have hf := (contDiff_stretch hε).comp (contDiff_snd (E := EuclideanSpace ℝ (Fin 4)))
  exact contDiff_pi.2 fun k => Complex.equivRealProdCLM.symm.contDiff.comp
    ((hf.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst)).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd).div hf
        fun a => (stretch_pos hε a.2).ne').neg)

/-- Its inverse is smooth. -/
theorem contDiffAt_deformedInverse (hε : 0 < ε) {z : Fin 4 → ℂ}
    (hz : ∑ k, z k ^ 2 = (ε : ℂ)) : ContDiffAt ℝ ∞ deformedInverse z := by
  have hr : ContDiff ℝ ∞ realPart := (contDiff_piLp 2).2 fun k =>
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  have hi : ContDiff ℝ ∞ imagPart := (contDiff_piLp 2).2 fun k =>
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  have h0 := realPart_pos hε hz
  have hn := hr.contDiffAt.norm ℝ (x := z) (norm_pos_iff.1 h0)
  exact ((hn.inv h0.ne').smul hr.contDiffAt).prodMk (hn.smul hi.contDiffAt).neg

/-- The velocity of a point of the quadric. -/
theorem fderiv_deformedPoint (hε : 0 < ε)
    (a v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    fderiv ℝ (deformedPoint ε) a v k =
      ⟨stretch ε a.2 * v.1 k + a.1 k * fderiv ℝ (stretch ε) a.2 v.2,
        -((stretch ε a.2 * v.2 k - a.2 k * fderiv ℝ (stretch ε) a.2 v.2) / stretch ε a.2 ^ 2)⟩ := by
  have hd := ((contDiff_deformedPoint hε).differentiable (by simp) a).hasFDerivAt
  have hk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp a hd
  have hf := ((contDiff_stretch hε).differentiable (by simp) a.2).hasFDerivAt.comp a
    (hasFDerivAt_snd (𝕜 := ℝ))
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp a (hasFDerivAt_fst (𝕜 := ℝ)))
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp a (hasFDerivAt_snd (𝕜 := ℝ)))
  refine Complex.ext ?_ ?_
  · have := DFunLike.congr_fun ((Complex.reCLM.hasFDerivAt.comp a hk).unique (hf.mul h1)) v
    simpa using this
  · have h0 := (stretch_pos hε a.2).ne'
    have hi := (hasDerivAt_inv h0).comp_hasFDerivAt a hf
    refine (DFunLike.congr_fun ((Complex.imCLM.hasFDerivAt.comp a hk).unique
      (h2.mul hi).neg) v).trans ?_
    show -(a.2 k * (-(stretch ε a.2 ^ 2)⁻¹ * fderiv ℝ (stretch ε) a.2 v.2) +
      (stretch ε a.2)⁻¹ * v.2 k) = -((_ - _) / _)
    field_simp
    ring

/-- **The diffeomorphism is symplectic**: it pulls `∑ dxₖ ∧ dyₖ` back to the canonical form. -/
theorem sum_fderiv_deformedPoint (hε : 0 < ε)
    {a u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ cotangentSphereTangent a) (hv : v ∈ cotangentSphereTangent a) :
    ∑ k, ((fderiv ℝ (deformedPoint ε) a u k).re * (fderiv ℝ (deformedPoint ε) a v k).im -
      (fderiv ℝ (deformedPoint ε) a v k).re * (fderiv ℝ (deformedPoint ε) a u k).im) =
        canonicalForm a ![u, v] := by
  have hf := (stretch_pos hε a.2).ne'
  have hu1 := hu.1
  have hu2 := hu.2
  have hv1 := hv.1
  have hv2 := hv.2
  rw [canonicalForm_apply]
  simp only [fderiv_deformedPoint hε, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_four] at hu1 hu2 hv1 hv2 ⊢
  generalize stretch ε a.2 = f at hf ⊢
  generalize fderiv ℝ (stretch ε) a.2 u.2 = g₁
  generalize fderiv ℝ (stretch ε) a.2 v.2 = g₂
  field_simp
  linear_combination g₂ * f * hu2 - g₁ * f * hv2

/-- **The limit is the conifold transition**, followed by the collapse onto the cone. -/
theorem tendsto_deformedPoint {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) :
    Tendsto (fun ε => deformedPoint ε a) (𝓝 0) (𝓝 (quadricPoint (conifoldMap a).2)) := by
  have h0 : quadricPoint (conifoldMap a).2 = deformedPoint 0 a := by
    rw [conifoldMap_eq ha hp, coneLift, quadricPoint_quadricMatrix]
    funext k
    apply Complex.ext <;> simp [conePoint, deformedPoint, stretch_zero]
  have hf : ContinuousAt (fun ε => stretch ε a.2) 0 := by
    unfold stretch
    fun_prop
  have hne : stretch 0 a.2 ≠ 0 := by
    rw [stretch_zero]
    positivity
  rw [h0]
  refine tendsto_pi_nhds.2 fun k => ?_
  exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
    ((hf.mul continuousAt_const).prodMk_nhds (continuousAt_const.div hf hne).neg)

end FurtherNotions.SkeinCountTests

end
