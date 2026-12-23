/-
Two exact circles in the plane without a point.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Cylinder.Embedding
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Lagrangian

/-!
# Two exact circles of the cylinder

The circles with the centres `-1` and `1` through `i` and `-i` go once round the plane without `0`.
They are compact exact Lagrangian submanifolds, graded by the angles of their points over the other
centre, and they are transverse.

## Main definitions and results

* `FurtherNotions.KahlerFloer.Cylinder.lagrangian`, `FurtherNotions.KahlerFloer.Cylinder.grading`: the
  circles.
* `FurtherNotions.KahlerFloer.Cylinder.isGradedLagrangian_lagrangian`: they are graded exact Lagrangian
  submanifolds.
* `FurtherNotions.KahlerFloer.Cylinder.tangent_inf_tangent`: they are transverse.
-/

open Complex Set Metric EmbeddedKahler
open FurtherNotions.KahlerFloer.Lens (power normSq_sub power_add sq_div_norm_sq hasSquaredPhase_span)
open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherNotions.KahlerFloer.Cylinder

/-- The circle as a subset of the vector space. -/
def lagrangian (σ : ℝ) : Set Space := embedding '' circle σ

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)

/-- The circle as the image of the unit circle. -/
def onCircle (σ : ℝ) (w : sphere (0 : ℂ) 1) : Space := curve (σ + √2 * w)

include hσ in
/-- The circles avoid the point. -/
theorem ne_zero_of_power_eq_zero {ζ : ℂ} (h : power σ ζ = 0) : ζ ≠ 0 := by
  rintro rfl
  rcases hσ with rfl | rfl <;> norm_num [power] at h

include hσ in
theorem lagrangian_eq_range : lagrangian σ = range (onCircle σ) := by
  ext y
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have h2 : (√2 : ℂ) ≠ 0 := by simp
    refine ⟨⟨(ζ.1 0 - σ) / √2, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        normSq_div, normSq_sub hζ, normSq_ofReal, Real.mul_self_sqrt zero_le_two]
      norm_num
    · show curve _ = curve _
      rw [mul_div_cancel₀ _ h2, add_sub_cancel]
  · rintro ⟨w, rfl⟩
    have h := power_add (σ := σ) (mem_sphere_zero_iff_norm.1 w.2)
    exact ⟨⟨fun _ => σ + √2 * w, ne_zero_of_power_eq_zero hσ h⟩, h, rfl⟩

include hσ in
/-- The circle is smooth. -/
theorem contMDiff_onCircle : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (onCircle σ) := fun w =>
  ContMDiffAt.comp (g := fun w : ℂ => curve (σ + √2 * w)) w
    (ContDiffAt.comp (g := curve) (f := fun w : ℂ => σ + √2 * w) (w : ℂ)
      (contDiffAt_curve (ne_zero_of_power_eq_zero hσ
        (power_add (σ := σ) (mem_sphere_zero_iff_norm.1 w.2)))) (by fun_prop)).contMDiffAt
    (contMDiff_coe_sphere (n := 1) w)

include hσ in
theorem isCompact_lagrangian : IsCompact (lagrangian σ) := by
  rw [lagrangian_eq_range hσ]
  exact isCompact_range (contMDiff_onCircle hσ).continuous

include hσ in
/-- **The circles are submanifolds.** -/
theorem isSubmanifold_lagrangian : HigherBord.IsSubmanifold 1 (lagrangian σ) := by
  rw [lagrangian_eq_range hσ]
  set p : Space → ℂ := fun y => (y 0 - σ) * (√2 : ℂ)⁻¹
  have hl : p ∘ onCircle σ = Subtype.val := funext fun w => by
    show (σ + √2 * (w : ℂ) - σ) * (√2 : ℂ)⁻¹ = w
    rw [add_sub_cancel_left, mul_comm, inv_mul_cancel_left₀ (by simp)]
  have h := HigherBord.isSubmanifold_range_of_isClosedEmbedding (contMDiff_onCircle hσ)
    ((contMDiff_onCircle hσ).continuous.isClosedEmbedding fun w w' hw => Subtype.ext
      ((congrFun hl w).symm.trans ((congrArg p hw).trans (congrFun hl w')))) fun w v v' hv => ?_
  · simpa using h
  · refine Manifold.injective_mfderiv_coe_sphere w ?_
    have hp : DifferentiableAt ℝ p (onCircle σ w) :=
      (((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ).differentiableAt.sub_const
        _).mul_const _
    have h1 := mfderiv_comp w (I'' := 𝓘(ℝ, ℂ)) (g := p) hp.mdifferentiableAt
      ((contMDiff_onCircle hσ).mdifferentiableAt (by simp))
    rw [← hl, h1]
    exact congrArg (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, ℂ) p (onCircle σ w)) hv

include hσ in
/-- **The tangent lines of the circles.** -/
theorem tangent_lagrangian {ζ : plane} (hζ : ζ ∈ circle σ) : tangent (lagrangian σ) (embedding ζ) =
    Submodule.span ℝ {(I * (ζ.1 0 - σ)) • velocity (ζ.1 0)} := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 fun w hw => ?_) ?_
  · obtain ⟨c, rfl⟩ := mem_tangent_range_iff.1 (Submodule.subset_span
      (tangentConeAt_mono (image_subset_range embedding _) hw))
    have hc := ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ).hasFDerivAt
      (x := embedding ζ)
    have hre := Complex.reCLM.hasFDerivAt.comp (embedding ζ) hc
    have him := Complex.imCLM.hasFDerivAt.comp (embedding ζ) hc
    have h := SeidelSmith.apply_eq_zero_of_mem_tangentConeAt (T := lagrangian σ)
      (((hre.sub_const σ).pow 2).add (him.pow 2)) ?_ hw
    · have hζ' : ((ζ.1 0).re - σ) ^ 2 + (ζ.1 0).im ^ 2 - 2 = 0 := hζ
      simp [velocity, embedding, curve] at h
      refine Submodule.mem_span_singleton.2
        ⟨(((ζ.1 0).re - σ) * c.im - (ζ.1 0).im * c.re) / 2, ?_⟩
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      apply Complex.ext <;> simp
      · linear_combination c.re / 2 * hζ' - ((ζ.1 0).re - σ) / 4 * h
      · linear_combination c.im / 2 * hζ' - (ζ.1 0).im / 4 * h
    · rintro _ ⟨ζ', hζ', rfl⟩
      have h1 : ((ζ.1 0).re - σ) ^ 2 + (ζ.1 0).im ^ 2 - 2 = 0 := hζ
      have h2 : ((ζ'.1 0).re - σ) ^ 2 + (ζ'.1 0).im ^ 2 - 2 = 0 := hζ'
      show ((ζ'.1 0).re - σ) ^ 2 + (ζ'.1 0).im ^ 2 = ((ζ.1 0).re - σ) ^ 2 + (ζ.1 0).im ^ 2
      linarith
  · rw [SeidelSmith.finrank_tangent_of_isSubmanifold (isSubmanifold_lagrangian hσ)
      (mem_image_of_mem embedding hζ)]
    exact finrank_span_le_card _

/-! ### Primitives of the Liouville form -/

/-- A holomorphic function whose imaginary part is a primitive of the Liouville form on the
circle. -/
def potential (σ : ℝ) (y : Space) : ℂ :=
  log (σ * (y 0 - y 1)) + σ * (y 0 - y 1) / 2

/-- The domain of the logarithms of the potential and of the grading. -/
def domain (σ : ℝ) : Set Space :=
  {y | σ * (y 0 - y 1) ∈ slitPlane ∧ σ * y 0 + 1 ∈ slitPlane}

theorem isOpen_domain : IsOpen (domain σ) :=
  (isOpen_slitPlane.preimage (by fun_prop)).inter (isOpen_slitPlane.preimage (by fun_prop))

theorem contDiffOn_potential : ContDiffOn ℂ ∞ (potential σ) (domain σ) := by
  intro y hy
  have h1 := ContDiffAt.comp (n := ∞) (f := fun y : Space => σ * (y 0 - y 1)) y
    (contDiffAt_log hy.1) (by fun_prop)
  exact (h1.add (by fun_prop)).contDiffWithinAt

theorem fderiv_potential {y : Space} (hy : y ∈ domain σ) (v : Space) : fderiv ℂ (potential σ) y v =
    σ * (v 0 - v 1) / (σ * (y 0 - y 1)) + σ * (v 0 - v 1) / 2 := by
  have h0 := fun i : Fin 2 => (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt (x := y)
  have h1 := ((h0 0).sub (h0 1)).const_mul (σ : ℂ)
  refine (DFunLike.congr_fun (HasFDerivAt.congr_of_eventuallyEq
    ((h1.clog hy.1).add (h1.mul_const (1 / 2))) (.of_forall fun y => ?_)).fderiv v).trans ?_
  · simp [potential]
    ring
  · simp
    generalize y.ofLp 0 - y.ofLp 1 = t
    ring

include hσ in
/-- The logarithms are defined on the circle. -/
theorem embedding_mem_domain {ζ : plane} (hζ : ζ ∈ circle σ) : embedding ζ ∈ domain σ := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ζ.1 0 = ⟨a, b⟩ := ⟨_, _, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = a * a + b * b := ⟨_, rfl⟩
  have h : (a - σ) ^ 2 + b ^ 2 - 2 = 0 := by simpa [circle, power, hab] using hζ
  have h2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : 2 * (σ * a) = n - 1 := by linear_combination -h + h2 - hn
  have h0 : 0 < n := by
    rw [hn, ← normSq_mk, ← hab]
    exact normSq_pos.2 ζ.2
  constructor
  · show σ * (ζ.1 0 - (ζ.1 0)⁻¹) ∈ slitPlane
    rw [hab, mem_slitPlane_iff]
    simp only [mul_re, mul_im, sub_re, sub_im, inv_re, inv_im, ofReal_re, ofReal_im, normSq_mk,
      ← hn, zero_mul, sub_zero, add_zero]
    by_cases hb : b = 0
    · refine .inl ?_
      have ha : a ≠ 0 := by
        rintro rfl
        simp [hn, hb] at h0
      have : σ * (a - a / n) = 2 * a ^ 2 / n := by
        field_simp
        linear_combination -σ * hσa + 2 * a * h2
      rw [this]
      positivity
    · refine .inr ?_
      rw [neg_div, sub_neg_eq_add, div_eq_mul_inv, ← mul_one_add b]
      exact mul_ne_zero (fun h => by simp [h] at h2) (mul_ne_zero hb (by positivity))
  · refine .inl ?_
    show 0 < (σ * ζ.1 0 + 1).re
    rw [hab]
    simp
    linarith

/-- The identity behind the primitives, for the coordinate `1 + w` on the first circle. -/
theorem im_identity {w : ℂ} (hw : (starRingEnd ℂ) w = 2 / w) (h0 : w ≠ 0) (h1 : 1 + w ≠ 0)
    (h2 : w + 2 ≠ 0) :
    (I * (1 + 1 / (1 + w) ^ 2) * (1 + w) / (w + 2) + I * w * (1 + 1 / (1 + w) ^ 2) / 2 -
      (I * w * ((w + 2) / w) - I * w / (1 + w) ^ 2 * (w / (w + 2))) / 2).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have e1 : 1 + 2 / w ≠ 0 := by
    rw [← div_self h0, ← add_div]
    exact div_ne_zero h2 h0
  have e2 : 2 / w + 2 ≠ 0 := by
    rw [div_add' _ _ _ h0]
    exact div_ne_zero (fun h => h1 (by linear_combination h / 2)) h0
  have f1 : 2 + w ≠ 0 := by rwa [add_comm]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, conj_I, hw, map_ofNat, map_one]
  field_simp
  ring

include hσ in
/-- The coordinate `w` about the centre, turned to the first circle. -/
theorem exists_turned {ζ : plane} (hζ : ζ ∈ circle σ) : ∃ w : ℂ, ζ.1 0 = σ * (1 + w) ∧ w ≠ 0 ∧
    (starRingEnd ℂ) w = 2 / w ∧ 1 + w ≠ 0 ∧ w + 2 ≠ 0 := by
  have hσσ : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : (σ : ℂ) ≠ 0 := left_ne_zero_of_mul (hσσ.trans_ne one_ne_zero)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, ζ.1 0 = σ * (1 + w) :=
    ⟨σ * ζ.1 0 - 1, by linear_combination -ζ.1 0 * hσσ⟩
  have hn : normSq w = 2 := by
    have h1 := normSq_sub hζ
    rw [hw, show σ * (1 + w) - σ = σ * w by ring, map_mul, normSq_ofReal] at h1
    rcases hσ with rfl | rfl <;> linarith
  have h0 : w ≠ 0 := by
    rintro rfl
    simp at hn
  refine ⟨w, hw, h0, ?_, fun h => ζ.2 (by rw [hw, h, mul_zero]), fun h => ?_⟩
  · rw [eq_div_iff h0, ← normSq_eq_conj_mul_self, hn]
    norm_num
  · rw [eq_neg_of_add_eq_zero_left h] at hn
    norm_num at hn

include hσ in
/-- **A primitive of the Liouville form.** -/
theorem im_fderiv_potential {ζ : plane} (hζ : ζ ∈ circle σ) :
    (fderiv ℂ (potential σ) (embedding ζ) ((I * (ζ.1 0 - σ)) • velocity (ζ.1 0))).im =
      liouvilleForm (embedding ζ) ((I * (ζ.1 0 - σ)) • velocity (ζ.1 0)) := by
  obtain ⟨w, hw, h0, hc, h1, h2⟩ := exists_turned hσ hζ
  have key := im_identity hc h0 h1 h2
  rw [fderiv_potential (embedding_mem_domain hσ hζ), liouvilleForm, symplecticForm,
    PiLp.inner_apply, Fin.sum_univ_two, ← sub_eq_zero]
  simp only [embedding, curve, velocity, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ∀ z : ℂ, z.im / 2 = (z / 2).im from fun z => by simp, ← sub_im]
  refine (congrArg im ?_).trans key
  rw [hw]
  have f1 : 2 + w ≠ 0 := by rwa [add_comm]
  have f2 : 1 + w - (1 + w)⁻¹ = w * (2 + w) / (1 + w) := by
    field_simp
    ring
  have f3 : 1 + 2 / w = (2 + w) / w := by
    field_simp
    ring
  simp only [map_mul, map_inv₀, map_add, map_one, conj_ofReal, hc]
  rcases hσ with rfl | rfl
  · simp only [ofReal_one, one_mul, f2, f3, inv_div]
    field_simp
    ring
  · simp only [ofReal_one, ofReal_neg, neg_one_mul, inv_neg, ← neg_sub', f2, f3, inv_div]
    field_simp
    ring

/-! ### The gradings -/

/-- The grading of the circle with the centre `σ`. -/
def grading (σ : ℝ) (y : Space) : ℝ := 1 / 2 + arg (σ * y 0 + 1) / Real.pi

theorem continuousOn_grading : ContinuousOn (grading σ) (domain σ) := fun y hy =>
  (continuousAt_const.add ((ContinuousAt.comp (f := fun y : Space => σ * y 0 + 1) (x := y)
    (continuousAt_arg hy.2) (by fun_prop)).div_const _)).continuousWithinAt

include hσ in
/-- **The circles are graded.** -/
theorem isGrading_lagrangian : IsGrading volume (lagrangian σ) (grading σ) := by
  refine ⟨continuousOn_grading.mono (image_subset_iff.2 fun ζ hζ => embedding_mem_domain hσ hζ), ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [tangent_lagrangian hσ hζ]
  have hp : σ * ζ.1 0 + 1 ≠ 0 := slitPlane_ne_zero (embedding_mem_domain hσ hζ).2
  have hK : (normSq (ζ.1 0))⁻¹ ≠ 0 := inv_ne_zero (normSq_eq_zero.not.2 ζ.2)
  have he : volume (embedding ζ) (fun _ => (I * (ζ.1 0 - σ)) • velocity (ζ.1 0)) =
      ((normSq (ζ.1 0))⁻¹ : ℝ) * I * ((σ * ζ.1 0 + 1) * (starRingEnd ℂ) 1) := by
    obtain ⟨w, hw, h0, hc, h1, h2⟩ := exists_turned hσ hζ
    rw [volume_apply]
    push_cast
    rw [normSq_eq_conj_mul_self]
    simp only [embedding, curve, velocity, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have f3 : 1 + 2 / w = (w + 2) / w := by field_simp
    rw [hw]
    simp only [map_mul, map_add, map_one, conj_ofReal, hc, f3]
    rcases hσ with rfl | rfl
    · simp only [ofReal_one, one_mul]
      field_simp
      ring
    · simp only [ofReal_one, ofReal_neg, neg_one_mul]
      field_simp
      ring
  have h := sq_div_norm_sq hK hp one_ne_zero he
  refine hasSquaredPhase_span ?_ ?_
  · rw [he, map_one, mul_one]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hK) I_ne_zero) hp
  · rw [← h, arg_one, sub_zero]
    rfl

include hσ in
/-- **The circles are graded exact Lagrangian submanifolds.** -/
theorem isGradedLagrangian_lagrangian :
    IsGradedLagrangian (range embedding) volume (lagrangian σ) (grading σ) := by
  refine ⟨image_subset_range _ _, isSubmanifold_lagrangian hσ, ?_, ⟨domain σ,
    fun y => (potential σ y).im, isOpen_domain, image_subset_iff.2 fun ζ hζ =>
      embedding_mem_domain hσ hζ, imCLM.contDiff.comp_contDiffOn
        (contDiffOn_potential.restrict_scalars ℝ), ?_⟩, isGrading_lagrangian hσ⟩
  · rintro _ ⟨ζ, hζ, rfl⟩ v hv w hw
    rw [tangent_lagrangian hσ hζ] at hv hw
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [symplecticForm, ← Complex.coe_smul s, ← Complex.coe_smul t, inner_smul_left,
      inner_smul_right, inner_self_eq_norm_sq_to_K, conj_ofReal]
    simp [← ofReal_pow]
  · rintro _ ⟨ζ, hζ, rfl⟩ v hv
    rw [tangent_lagrangian hσ hζ] at hv
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have h := (imCLM.hasFDerivAt.comp (embedding ζ) ((((contDiffOn_potential (σ := σ)).contDiffAt
      (isOpen_domain.mem_nhds (embedding_mem_domain hσ hζ))).differentiableAt
        (by simp)).hasFDerivAt.restrictScalars ℝ)).fderiv
    refine (DFunLike.congr_fun h _).trans ?_
    rw [map_smul]
    refine (congrArg (s • ·) (im_fderiv_potential hσ hζ)).trans ?_
    generalize (I * (ζ.1 0 - σ)) • velocity (ζ.1 0) = v
    rw [liouvilleForm, liouvilleForm, symplecticForm, symplecticForm, ← Complex.coe_smul s,
      inner_smul_right, im_ofReal_mul, smul_eq_mul, mul_div_assoc]

/-- The corners are square roots of `-1`. -/
theorem sq_of_mem_inter {ζ : plane} (hζ : ζ ∈ circle (-1) ∩ circle 1) : (ζ.1 0) ^ 2 = -1 := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ζ.1 0 = ⟨a, b⟩ := ⟨_, _, rfl⟩
  have h1 : (a - -1) ^ 2 + b ^ 2 - 2 = 0 := by simpa [circle, power, hab] using hζ.1
  have h2 : (a - 1) ^ 2 + b ^ 2 - 2 = 0 := by simpa [circle, power, hab] using hζ.2
  obtain rfl : a = 0 := by linarith
  rw [hab]
  apply Complex.ext <;> simp [sq]
  linarith

/-- **The circles are transverse.** -/
theorem tangent_inf_tangent : ∀ y ∈ lagrangian (-1) ∩ lagrangian 1,
    tangent (lagrangian (-1)) y ⊓ tangent (lagrangian 1) y = ⊥ := by
  rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩
  have hζ' : ζ ∈ circle 1 :=
    (preimage_image_eq _ isKahlerEmbedding_embedding.1.isEmbedding.injective).le h
  rw [tangent_lagrangian (.inr rfl) hζ, tangent_lagrangian (.inl rfl) hζ', Submodule.eq_bot_iff]
  rintro v ⟨h₂, h₃⟩
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h₂
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h₃
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul,
    smul_left_inj (velocity_ne_zero _)] at ht
  have hI := sq_of_mem_inter ⟨hζ, hζ'⟩
  have h1 : (t - s : ℂ) * ζ.1 0 = t + s := by
    push_cast at ht
    linear_combination -I * ht + ((t - s) * ζ.1 0 - t - s) * I_sq
  have h2 : ((t + s) ^ 2 + (t - s) ^ 2 : ℝ) = 0 := by
    rw [← Complex.ofReal_eq_zero]
    push_cast
    linear_combination (t - s) ^ 2 * hI - (t + s + (t - s) * ζ.1 0) * h1
  have h3 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
  rw [h3, zero_smul]

end FurtherNotions.KahlerFloer.Cylinder
