/-
Two exact circles in the plane without two points.
-/
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Embedding

/-!
# Two exact circles

The circles with the centres `-1` and `1` are compact exact Lagrangian submanifolds of the plane
without `-2` and `2`, graded by the angles of their points over `3` and `-2`.

## Main definitions and results

* `FurtherNotions.KahlerFloer.Lens.lagrangian`, `FurtherNotions.KahlerFloer.Lens.grading`: the circles.
* `FurtherNotions.KahlerFloer.Lens.isGradedLagrangian_lagrangian`: they are graded exact Lagrangian
  submanifolds.
-/

open Complex Set Metric EmbeddedKahler
open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherNotions.KahlerFloer.Lens

/-- The circle with the centre `σ` as a subset of the vector space. -/
def lagrangian (σ : ℝ) : Set Space := embedding '' circle σ

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)

/-- The circle as the image of the unit circle. -/
def onCircle (σ : ℝ) (w : sphere (0 : ℂ) 1) : Space := curve (σ + √2 * w)

theorem normSq_sub {ζ : ℂ} (h : power σ ζ = 0) : normSq (ζ - σ) = 2 := by
  simp only [power] at h
  simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
  linarith

theorem power_add {w : ℂ} (hw : ‖w‖ = 1) : power σ (σ + √2 * w) = 0 := by
  have h := Complex.sq_norm w
  rw [hw, normSq_apply] at h
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp only [power, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  nlinarith

include hσ in
/-- The circles avoid the two points. -/
theorem ne_of_power_eq_zero {ζ : ℂ} (h : power σ ζ = 0) : ζ ≠ 2 ∧ ζ ≠ -2 := by
  constructor <;> rintro rfl <;> rcases hσ with rfl | rfl <;> norm_num [power] at h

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
    exact ⟨⟨fun _ => σ + √2 * w, ne_of_power_eq_zero hσ h⟩, h, rfl⟩

include hσ in
/-- The circle is smooth. -/
theorem contMDiff_onCircle : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (onCircle σ) := fun w => by
  have h := ne_of_power_eq_zero hσ (power_add (σ := σ) (mem_sphere_zero_iff_norm.1 w.2))
  exact ContMDiffAt.comp (g := fun w : ℂ => curve (σ + √2 * w)) w
    (ContDiffAt.comp (g := curve) (f := fun w : ℂ => σ + √2 * w) (w : ℂ)
      (contDiffAt_curve h.1 h.2) (by fun_prop)).contMDiffAt
    (contMDiff_coe_sphere (n := 1) w)

include hσ in
theorem isCompact_lagrangian : IsCompact (lagrangian σ) := by
  rw [lagrangian_eq_range hσ]
  exact isCompact_range (contMDiff_onCircle hσ).continuous

include hσ in
/-- **The circles are submanifolds.** -/
theorem isSubmanifold_lagrangian : HigherBord.IsSubmanifold 1 (lagrangian σ) := by
  rw [lagrangian_eq_range hσ]
  set p : Space → ℂ := fun y => (coordinate y - σ) * (√2 : ℂ)⁻¹
  have hl : p ∘ onCircle σ = Subtype.val := funext fun w => by
    rw [Function.comp_apply, onCircle]
    simp only [p]
    rw [coordinate_curve, add_sub_cancel_left, mul_comm, inv_mul_cancel_left₀ (by simp)]
  have h := HigherBord.isSubmanifold_range_of_isClosedEmbedding (contMDiff_onCircle hσ)
    ((contMDiff_onCircle hσ).continuous.isClosedEmbedding fun w w' hw => Subtype.ext
      ((congrFun hl w).symm.trans ((congrArg p hw).trans (congrFun hl w')))) fun w v v' hv => ?_
  · simpa using h
  · refine Manifold.injective_mfderiv_coe_sphere w ?_
    have hp : DifferentiableAt ℝ p (onCircle σ w) :=
      ((coordinate.restrictScalars ℝ).differentiableAt.sub_const _).mul_const _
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
    have hc := (coordinate.restrictScalars ℝ).hasFDerivAt (x := embedding ζ)
    have hre := Complex.reCLM.hasFDerivAt.comp (embedding ζ) hc
    have him := Complex.imCLM.hasFDerivAt.comp (embedding ζ) hc
    have h := SeidelSmith.apply_eq_zero_of_mem_tangentConeAt (T := lagrangian σ)
      (((hre.sub_const σ).pow 2).add (him.pow 2)) ?_ hw
    · have hζ' : ((ζ.1 0).re - σ) ^ 2 + (ζ.1 0).im ^ 2 - 2 = 0 := hζ
      simp [coordinate_velocity, embedding, coordinate_curve] at h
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
      simp only [embedding, Pi.add_apply, Function.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', coordinate_curve, reCLM_apply, imCLM_apply]
      linarith
  · rw [SeidelSmith.finrank_tangent_of_isSubmanifold (isSubmanifold_lagrangian hσ)
      (mem_image_of_mem embedding hζ)]
    exact finrank_span_le_card _

/-! ### Primitives of the Liouville form -/

/-- A holomorphic function whose imaginary part is a primitive of the Liouville form on the
circle. -/
def potential (σ : ℝ) (y : Space) : ℂ :=
  -2 * log (σ * coordinate y + 2) + 98 * log (3 - σ * coordinate y) +
    (σ * (4 * √3) * y 0 + (5 * σ - 2) * y 1 + (5 * σ + 2) * y 2) / 2

/-- The domain of the logarithms. -/
def domain (σ : ℝ) : Set Space :=
  {y | σ * coordinate y + 2 ∈ slitPlane ∧ 3 - σ * coordinate y ∈ slitPlane}

theorem isOpen_domain : IsOpen (domain σ) :=
  (isOpen_slitPlane.preimage (by fun_prop)).inter (isOpen_slitPlane.preimage (by fun_prop))

theorem contDiffOn_potential : ContDiffOn ℂ ∞ (potential σ) (domain σ) := by
  intro y hy
  have h1 := ContDiffAt.comp (n := ∞) (f := fun y : Space => σ * coordinate y + 2) y
    (contDiffAt_log hy.1) (by fun_prop)
  have h2 := ContDiffAt.comp (n := ∞) (f := fun y : Space => 3 - σ * coordinate y) y
    (contDiffAt_log hy.2) (by fun_prop)
  exact (((contDiffAt_const.mul h1).add (contDiffAt_const.mul h2)).add
    (by fun_prop)).contDiffWithinAt

theorem fderiv_potential {y : Space} (hy : y ∈ domain σ) (v : Space) : fderiv ℂ (potential σ) y v =
    -2 * (σ * coordinate v / (σ * coordinate y + 2)) + 98 *
      (-σ * coordinate v / (3 - σ * coordinate y)) +
      (σ * (4 * √3) * v 0 + (5 * σ - 2) * v 1 + (5 * σ + 2) * v 2) / 2 := by
  have hc := coordinate.hasFDerivAt (x := y)
  have h1 := (((hc.const_mul (σ : ℂ)).add_const 2).clog hy.1).const_mul (-2)
  have h2 := (((hc.const_mul (σ : ℂ)).const_sub 3).clog hy.2).const_mul 98
  have h0 := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt (x := y)
  have h3 := ((((h0 0).const_mul (σ * (4 * √3) : ℂ)).add ((h0 1).const_mul (5 * σ - 2 : ℂ))).add
    ((h0 2).const_mul (5 * σ + 2 : ℂ))).const_mul (1 / 2)
  refine (DFunLike.congr_fun (HasFDerivAt.congr_of_eventuallyEq ((h1.add h2).add h3)
    (.of_forall fun y => ?_)).fderiv v).trans ?_
  · simp [potential]
    ring
  · simp
    ring

include hσ in
/-- The logarithms are defined on the circle. -/
theorem embedding_mem_domain {ζ : plane} (hζ : ζ ∈ circle σ) : embedding ζ ∈ domain σ := by
  have h : ((ζ.1 0).re - σ) ^ 2 + (ζ.1 0).im ^ 2 - 2 = 0 := hζ
  have h1 : 0 < σ * (ζ.1 0).re + 2 ∧ 0 < 3 - σ * (ζ.1 0).re := by
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith [sq_nonneg (ζ.1 0).im]
  constructor <;> refine .inl ?_
  · simpa [embedding, coordinate_curve] using h1.1
  · simpa [embedding, coordinate_curve] using h1.2

/-- The identity behind the primitives, for the coordinate `w + 1` on the first circle. -/
theorem im_identity {w : ℂ} (hw : (starRingEnd ℂ) w = 2 / w) (h0 : w ≠ 0) (h1 : w + 3 ≠ 0)
    (h1' : 2 + 3 * w ≠ 0) (h2 : 2 - w ≠ 0) (h3 : w - 1 ≠ 0) :
    (-2 * (I * w / (w + 3)) - 98 * (I * w / (2 - w)) + (48 * (I * w) +
      3 * (-7 / (w + 3) ^ 2 * (I * w)) + 7 * (-7 / (w - 1) ^ 2 * (I * w))) / 2 -
      (48 * (1 + 2 / w) * (I * w) + 7 * w / (2 + 3 * w) * (-7 / (w + 3) ^ 2 * (I * w)) +
        7 * w / (2 - w) * (-7 / (w - 1) ^ 2 * (I * w))) / 2).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have e1 : 2 / w + 3 ≠ 0 := by
    rw [div_add' _ _ _ h0]
    exact div_ne_zero (by simpa using h1') h0
  have e2 : 2 - 2 / w ≠ 0 := by
    rw [sub_div' h0]
    exact div_ne_zero (fun h => h3 (by linear_combination h / 2)) h0
  have e3 : 2 / w - 1 ≠ 0 := by
    rw [div_sub' h0]
    exact div_ne_zero (fun h => h2 (by linear_combination h)) h0
  have e4 : 2 + 3 * (2 / w) ≠ 0 := by
    rw [mul_div, add_div' _ _ _ h0]
    exact div_ne_zero (fun h => h1 (by linear_combination h / 2)) h0
  have f1 : 2 + w * 3 ≠ 0 := by rwa [mul_comm]
  have f2 : 3 + w ≠ 0 := by rwa [add_comm]
  have f3 : -1 + w ≠ 0 := by rwa [neg_add_eq_sub]
  simp only [map_add, map_sub, map_mul, map_div₀, map_neg, map_pow, conj_I, hw, map_ofNat, map_one]
  field_simp
  ring

include hσ in
/-- The coordinate `w` about the centre, turned to the first circle. -/
theorem exists_turned {ζ : plane} (hζ : ζ ∈ circle σ) : ∃ w : ℂ, w = σ * (ζ.1 0 - σ) ∧ w ≠ 0 ∧
    (starRingEnd ℂ) w = 2 / w ∧ w + 3 ≠ 0 ∧ 2 + 3 * w ≠ 0 ∧ 2 - w ≠ 0 ∧ w - 1 ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = σ * (ζ.1 0 - σ) := ⟨_, rfl⟩
  have hn : normSq w = 2 := by
    rw [hw, map_mul, normSq_sub hζ, normSq_ofReal]
    rcases hσ with rfl | rfl <;> norm_num
  have hne : ∀ {u : ℂ}, normSq u ≠ 2 → w ≠ u := fun h h' => h (h' ▸ hn)
  have h0 : w ≠ 0 := hne (by norm_num)
  refine ⟨w, hw, h0, ?_, fun h => hne (by norm_num) (eq_neg_of_add_eq_zero_left h),
    fun h => hne (u := -2 / 3) (by norm_num) (by linear_combination h / 3),
    fun h => hne (by norm_num) (sub_eq_zero.1 h).symm, fun h => hne (by norm_num) (sub_eq_zero.1 h)⟩
  rw [eq_div_iff h0, ← normSq_eq_conj_mul_self, hn]
  norm_num

include hσ in
/-- **A primitive of the Liouville form.** -/
theorem im_fderiv_potential {ζ : plane} (hζ : ζ ∈ circle σ) :
    (fderiv ℂ (potential σ) (embedding ζ) ((I * (ζ.1 0 - σ)) • velocity (ζ.1 0))).im =
      liouvilleForm (embedding ζ) ((I * (ζ.1 0 - σ)) • velocity (ζ.1 0)) := by
  obtain ⟨w, hw, h0, hc, h1, h4, h2, h3⟩ := exists_turned hσ hζ
  have key := im_identity hc h0 h1 h4 h2 h3
  rw [fderiv_potential (embedding_mem_domain hσ hζ), liouvilleForm, symplecticForm,
    PiLp.inner_apply, Fin.sum_univ_three, ← sub_eq_zero]
  simp only [embedding, coordinate_curve, map_smul, coordinate_velocity, smul_eq_mul, mul_one,
    PiLp.smul_apply, RCLike.inner_apply]
  rw [show ∀ z : ℂ, z.im / 2 = (z / 2).im from fun z => by simp, ← sub_im]
  refine (congrArg im ?_).trans key
  have s3 : (√3 : ℂ) * √3 = 3 := by norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have c1 : (starRingEnd ℂ) (7 / (w + 3)) = 7 * w / (2 + 3 * w) := by
    rw [map_div₀, map_add, hc, map_ofNat, map_ofNat, div_add' _ _ _ h0, div_div_eq_mul_div]
  have c2 : (starRingEnd ℂ) (7 / (w - 1)) = 7 * w / (2 - w) := by
    rw [map_div₀, map_sub, hc, map_ofNat, map_one, div_sub' h0, div_div_eq_mul_div, mul_one]
  have c0 : (starRingEnd ℂ) (w + 1) = 1 + 2 / w := by rw [map_add, hc, map_one, add_comm]
  simp only [curve, velocity]
  rcases hσ with rfl | rfl
  · obtain hz : ζ.1 0 = w + 1 := by rw [hw]; push_cast; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz, map_mul,
      map_ofNat, conj_ofReal, c0, show w + 1 + 2 = w + 3 by ring, show w + 1 - 2 = w - 1 by ring,
      c1, c2, ofReal_one, show 1 * (w + 1) + 2 = w + 3 by ring,
      show 3 - 1 * (w + 1) = 2 - w by ring]
    linear_combination (8 * I * w - 8 * I * w * (1 + 2 / w)) * s3
  · obtain hz : ζ.1 0 = -(w + 1) := by rw [hw]; push_cast; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz, map_mul, map_neg,
      map_ofNat, conj_ofReal, c0, show -(w + 1) + 2 = -(w - 1) by ring,
      show -(w + 1) - 2 = -(w + 3) by ring, div_neg, neg_sq,
      c1, c2, ofReal_one, ofReal_neg, show -1 * -(w + 1) + 2 = w + 3 by ring,
      show 3 - -1 * -(w + 1) = 2 - w by ring]
    linear_combination (8 * I * w - 8 * I * w * (1 + 2 / w)) * s3

/-! ### The gradings -/

/-- The grading of the circle with the centre `σ`. -/
def grading (σ : ℝ) (y : Space) : ℝ :=
  1 / 2 + (arg (3 - σ * coordinate y) - arg (σ * coordinate y + 2)) / Real.pi

theorem continuousOn_grading : ContinuousOn (grading σ) (domain σ) := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := ContinuousAt.comp (f := fun y : Space => σ * coordinate y + 2) (x := y)
    (continuousAt_arg hy.1) (by fun_prop)
  have h2 := ContinuousAt.comp (f := fun y : Space => 3 - σ * coordinate y) (x := y)
    (continuousAt_arg hy.2) (by fun_prop)
  exact continuousAt_const.add ((h2.sub h1).div_const _)

/-- The squared phase of a number that is known up to a real factor. -/
theorem sq_div_norm_sq {e p q : ℂ} {K : ℝ} (hK : K ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : e = K * I * (p * (starRingEnd ℂ) q)) :
    (Circle.exp (2 * Real.pi * (1 / 2 + (arg p - arg q) / Real.pi)) : ℂ) =
      e ^ 2 / (‖e‖ : ℂ) ^ 2 := by
  have hp' : (‖p‖ : ℂ) ≠ 0 := by simpa
  have hq' : (‖q‖ : ℂ) ≠ 0 := by simpa
  have hK' : (K : ℂ) ≠ 0 := by simpa
  have e1 : p = ‖p‖ * exp (arg p * I) := (norm_mul_exp_arg_mul_I p).symm
  have e2 : (starRingEnd ℂ) q = ‖q‖ * exp (-(arg q * I)) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I q]
    rw [map_mul, ← exp_conj, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg]
  have e3 : ‖e‖ ^ 2 = K ^ 2 * ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    rw [he]
    simp [mul_pow]
    ring
  have e4 : (Circle.exp (2 * Real.pi * (1 / 2 + (arg p - arg q) / Real.pi)) : ℂ) =
      -(exp (arg p * I) ^ 2 * exp (-(arg q * I)) ^ 2) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [Circle.coe_exp, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← neg_one_mul, ← exp_pi_mul_I,
      ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [e4, show (‖e‖ : ℂ) ^ 2 = K ^ 2 * ‖p‖ ^ 2 * ‖q‖ ^ 2 from mod_cast e3,
    eq_div_iff (by simp [hK, hp, hq]), he, e2]
  linear_combination ((K : ℂ) ^ 2 * ‖q‖ ^ 2 * exp (-(arg q * I)) ^ 2) *
    ((p + ‖p‖ * exp (arg p * I)) * e1 - p ^ 2 * I_sq)

/-- The squared phase of a line. -/
theorem hasSquaredPhase_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {η : E [⋀^Fin 1]→ₗ[ℂ] ℂ} {v : E} {z : Circle} (hv : η (fun _ => v) ≠ 0)
    (hz : (z : ℂ) = η (fun _ => v) ^ 2 / (‖η fun _ => v‖ : ℂ) ^ 2) :
    HasSquaredPhase η (Submodule.span ℝ {v}) z := by
  have h0 : v ≠ 0 := fun h => hv (by rw [h]; exact η.map_coord_zero 0 rfl)
  set b := (Module.Basis.singleton (Fin 1) ℝ).map (LinearEquiv.toSpanNonzeroSingleton ℝ E v h0)
  have hb : (fun i => (b i : E)) = fun _ => v := funext fun i => by simp [b]
  exact ⟨b, hb ▸ hv, hb ▸ hz⟩

include hσ in
/-- **The circles are graded.** -/
theorem isGrading_lagrangian : IsGrading volume (lagrangian σ) (grading σ) := by
  refine ⟨continuousOn_grading.mono (image_subset_iff.2 fun ζ hζ => embedding_mem_domain hσ hζ), ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [tangent_lagrangian hσ hζ]
  have hd := embedding_mem_domain hσ hζ
  simp only [domain, embedding, coordinate_curve, mem_ofPred_eq] at hd
  have hp := slitPlane_ne_zero hd.2
  have hq := slitPlane_ne_zero hd.1
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hK : 392 * √3 * σ / (normSq (3 - σ * ζ.1 0) * normSq (σ * ζ.1 0 + 2)) ≠ 0 :=
    div_ne_zero (by simp [hσ0]) (by simp [hp, hq])
  have he : volume (embedding ζ) (fun _ => (I * (ζ.1 0 - σ)) • velocity (ζ.1 0)) =
      (392 * √3 * σ / (normSq (3 - σ * ζ.1 0) * normSq (σ * ζ.1 0 + 2)) : ℝ) * I *
        ((3 - σ * ζ.1 0) * (starRingEnd ℂ) (σ * ζ.1 0 + 2)) := by
    obtain ⟨w, hw, h0, hc, h1, h4, h2, h3⟩ := exists_turned hσ hζ
    rw [volume_apply]
    simp only [embedding, curve, velocity]
    push_cast
    rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
    have f1 : 2 + w * 3 ≠ 0 := by rwa [mul_comm]
    rcases hσ with rfl | rfl
    · obtain hz : ζ.1 0 = w + 1 := by rw [hw]; push_cast; ring
      simp only [Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, hz, map_sub, map_add,
        map_ofNat, hc, ofReal_one, one_mul, mul_one, show w + 1 + 2 = w + 3 by ring,
        show w + 1 - 2 = w - 1 by ring, show 3 - (w + 1) = 2 - w by ring, add_sub_cancel_right]
      field_simp
      norm_num
    · obtain hz : ζ.1 0 = -(w + 1) := by rw [hw]; push_cast; ring
      simp only [Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, hz, map_sub, map_add,
        map_ofNat, hc, ofReal_one, ofReal_neg, neg_mul_neg, one_mul,
        show -(w + 1) + 2 = -(w - 1) by ring, show -(w + 1) - 2 = -(w + 3) by ring,
        show w + 1 + 2 = w + 3 by ring, show 3 - (w + 1) = 2 - w by ring,
        show -(w + 1) - -1 = -w by ring]
      field_simp
      norm_num
  have h := sq_div_norm_sq hK hp hq he
  refine hasSquaredPhase_span ?_ ?_
  · rw [he]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hK) I_ne_zero) (mul_ne_zero hp
      ((map_ne_zero _).2 hq))
  · rw [← h]
    simp [grading, embedding, coordinate_curve]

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

end FurtherNotions.KahlerFloer.Lens
