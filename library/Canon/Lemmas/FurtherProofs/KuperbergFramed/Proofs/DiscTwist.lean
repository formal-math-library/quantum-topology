/-
The number of a full turn of the frame across a disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ModelField
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ScrewNumber

/-!
# The number of a full turn across a disc

In three-space consider the disc of radius one in the plane of the first two coordinates. Crossing
this plane the frame makes a full turn about a direction `u`, which on the disc is nowhere the
opposite of the first vector of the frame, and turns back about the first vector. Outside the disc
`u` is nowhere the first vector, and far away its opposite, so that the two turns cancel. The
number of this change of frame is four times the winding number of the last two coordinates of `u`
along the boundary of the disc.

## Main results

* `FurtherProofs.KuperbergFramed.hasLocalNumber_discField`: the number for a direction which is
  constant across the disc.
* `FurtherProofs.KuperbergFramed.hasLocalNumber_turn`: the number in general.
-/

open Set Filter Module Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The projection of three-space to the plane of the first two coordinates. -/
def planeCoord : VecThree →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))

/-- Its value. -/
theorem planeCoord_apply (x : VecThree) : planeCoord x = ⟨x 0, x 1⟩ := rfl

/-- An angle which grows from zero to `π` between `-1` and `1`. -/
def rampAngle (s : ℝ) : ℝ := Real.pi / 2 * (1 + max (-1) (min 1 s))

/-- It is a right one at zero only. -/
theorem cos_rampAngle_eq_zero_iff (s : ℝ) : Real.cos (rampAngle s) = 0 ↔ s = 0 := by
  have hp := Real.pi_pos
  constructor
  · intro h
    have h1 : -1 ≤ max (-1) (min 1 s) := le_max_left _ _
    have h2 : max (-1) (min 1 s) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have h3 : rampAngle s = Real.pi / 2 := Real.injOn_cos
      ⟨by unfold rampAngle; nlinarith, by unfold rampAngle; nlinarith⟩
      ⟨by linarith, by linarith⟩ (h.trans Real.cos_pi_div_two.symm)
    have h4 : max (-1) (min 1 s) = 0 := by
      have := mul_left_cancel₀ (by positivity : Real.pi / 2 ≠ 0) (h3.trans (mul_one _).symm)
      linarith
    rcases le_total s 1 with h5 | h5
    · rw [min_eq_right h5] at h4
      rcases le_total (-1) s with h6 | h6
      · rwa [max_eq_right h6] at h4
      · rw [max_eq_left h6] at h4
        norm_num at h4
    · rw [min_eq_left h5] at h4
      norm_num at h4
  · rintro rfl
    simp [rampAngle]

variable {n : ℕ} {τ : ℂ →L[ℝ] ℂ} {z : ℂ}

/-- The constant is positive. -/
theorem modelConst_pos (n : ℕ) : 0 < modelConst n := by
  unfold modelConst
  positivity

/-- The roots are near the origin. -/
theorem norm_root_lt {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : z ^ n = (modelConst n * r : ℝ)) :
    ‖z‖ < 1 / 2 := by
  have hc := modelConst_pos n
  have hc1 : modelConst n < (1 / 2) ^ n := by
    rw [modelConst, pow_succ]
    linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n]
  have h1 := congrArg norm h
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  exact lt_of_pow_lt_pow_left₀ n (by norm_num)
    (h1.trans_lt (lt_of_le_of_lt (mul_le_of_le_one_right hc.le hr1) hc1))

/-- The cutoff is one near the roots. -/
theorem modelCut_eq_one {r : ℝ} (hr : r ≤ 3 / 4) : modelCut r = 1 := by
  rw [modelCut, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The model field is the first coordinate vector at the roots of the equation. -/
theorem modelField_eq_single_iff (hτ : ∀ z, ‖τ z‖ = ‖z‖) :
    modelField n τ z = EuclideanSpace.single 0 1 ↔ z ^ n = (modelConst n : ℂ) := by
  have hcut : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → z ^ n = (modelConst n * r : ℝ) → modelCut ‖z‖ = 1 :=
    fun hr hr1 h => modelCut_eq_one (by linarith [norm_root_lt hr hr1 h])
  unfold modelField
  split_ifs with hz
  · rw [hopfDir_eq_single_iff (Or.inl one_ne_zero), ← norm_eq_zero, hτ, norm_eq_zero, modelInner,
      sub_eq_zero]
    constructor
    · intro h
      have h1 := hcut (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) h
      rwa [h1, mul_one] at h
    · intro h
      rw [hcut zero_le_one le_rfl (by rwa [mul_one]), mul_one, h]
  · rw [hopfDir_eq_single_iff (Or.inr one_ne_zero)]
    refine iff_of_false one_ne_zero fun h => ?_
    linarith [norm_root_lt zero_le_one le_rfl (n := n) (z := z) (by rwa [mul_one])]

/-- The equation has `n` roots. -/
theorem exists_roots (n : ℕ) :
    ∃ S : Finset ℂ, S.card = n ∧ ∀ z, z ∈ S ↔ z ^ n = (modelConst n : ℂ) := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨∅, rfl, fun z => iff_of_false (Finset.notMem_empty z) fun hz => ?_⟩
    have h1 : (1 : ℝ) = modelConst 0 := by exact_mod_cast (pow_zero z).symm.trans hz
    norm_num [modelConst] at h1
  · have hc : (modelConst n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (modelConst_pos n).ne'
    have h2 := Complex.isPrimitiveRoot_exp n hn.ne'
    refine ⟨(Polynomial.nthRoots n (modelConst n : ℂ)).toFinset, ?_, fun z => by
      simp [Polynomial.mem_nthRoots hn]⟩
    rw [Multiset.toFinset_card_of_nodup (h2.nthRoots_nodup hc), h2.card_nthRoots,
      if_pos (IsAlgClosed.exists_pow_nat_eq _ hn)]

/-- The linear map of three-space given by a linear map of the plane and a multiple of the third
coordinate. -/
def modelSlope (τ : ℂ →L[ℝ] ℂ) (m : ℂ) : VecThree →L[ℝ] VecThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[Real.pi / 2 * v 2, 2 * (τ (m * planeCoord v)).re,
        2 * (τ (m * planeCoord v)).im]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by
        rw [map_smul, mul_smul_comm, map_smul]
        ext i
        fin_cases i <;> simp <;> ring }

/-- Its value. -/
theorem modelSlope_apply (τ : ℂ →L[ℝ] ℂ) (m : ℂ) (v : VecThree) :
    modelSlope τ m v = !₂[Real.pi / 2 * v 2, 2 * (τ (m * planeCoord v)).re,
      2 * (τ (m * planeCoord v)).im] := rfl

/-- Its determinant. -/
theorem det_modelSlope {δ : ℝ} (hδ : ∀ m, (τ m).re * (τ (m * Complex.I)).im -
    (τ m).im * (τ (m * Complex.I)).re = δ * Complex.normSq m) (m : ℂ) :
    (modelSlope τ m).det = 2 * Real.pi * Complex.normSq m * δ := by
  have h0 : planeCoord (EuclideanSpace.single 0 1) = 1 := by
    apply Complex.ext <;> simp [planeCoord_apply]
  have h1 : planeCoord (EuclideanSpace.single 1 1) = Complex.I := by
    apply Complex.ext <;> simp [planeCoord_apply]
  have h2 : planeCoord (EuclideanSpace.single 2 1) = 0 := by
    apply Complex.ext <;> simp [planeCoord_apply]
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, modelSlope_apply, h0, h1, h2]
  linear_combination 2 * Real.pi * hδ m

/-- **The derivative of the model at its counted points.** -/
theorem hasFDerivAt_model {x : VecThree} (hx : x 2 = 0)
    (hz : planeCoord x ^ n = (modelConst n : ℂ)) :
    HasFDerivAt (screwMap (fun x => rampAngle (x 2)) fun x => modelField n τ (planeCoord x))
      (modelSlope τ (n * planeCoord x ^ (n - 1))) x := by
  have hx1 := norm_root_lt zero_le_one le_rfl (n := n) (z := planeCoord x) (by rwa [mul_one])
  let p : VecThree → ℂ := fun y => τ (planeCoord y ^ n - modelConst n)
  have hp0 : p x = 0 := by simp [p, hz]
  have hp : HasFDerivAt p (τ.comp ((n * planeCoord x ^ (n - 1) : ℂ) • planeCoord)) x := by
    have h1 := ((hasDerivAt_pow n (planeCoord x)).hasFDerivAt.restrictScalars ℝ).comp x
      planeCoord.hasFDerivAt
    refine τ.hasFDerivAt.comp x ((h1.sub_const _).congr_fderiv ?_)
    ext v
    simp [mul_comm]
  have hre := Complex.reCLM.hasFDerivAt.comp x hp
  have him := Complex.imCLM.hasFDerivAt.comp x hp
  have hf : DifferentiableAt ℝ (fun y => (1 + Complex.normSq (p y))⁻¹) x := by
    simp only [Complex.normSq_apply]
    refine DifferentiableAt.inv ((differentiableAt_const _).add
      ((hre.differentiableAt.mul hre.differentiableAt).add
        (him.differentiableAt.mul him.differentiableAt))) ?_
    simp [hp0]
  have hmul : ∀ {g : VecThree → ℝ} {g' : VecThree →L[ℝ] ℝ}, HasFDerivAt g g' x → g x = 0 →
      HasFDerivAt (fun y => (1 + Complex.normSq (p y))⁻¹ * (2 * g y)) ((2 : ℝ) • g') x :=
    fun hg h0 => (hf.hasFDerivAt.mul (hg.const_mul 2)).congr_fderiv (by simp [h0, hp0])
  have heq : (screwMap (fun x => rampAngle (x 2)) fun x => modelField n τ (planeCoord x)) =ᶠ[𝓝 x]
      fun y => !₂[Real.pi / 2 * (1 + y 2), (1 + Complex.normSq (p y))⁻¹ * (2 * (p y).re),
        (1 + Complex.normSq (p y))⁻¹ * (2 * (p y).im)] := by
    have h1 : ∀ᶠ y in 𝓝 x, ‖planeCoord y‖ < 3 / 4 :=
      (isOpen_lt planeCoord.continuous.norm continuous_const).mem_nhds
        (show ‖planeCoord x‖ < 3 / 4 by linarith)
    have h2 : ∀ᶠ y : VecThree in 𝓝 x, |y 2| < 1 :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs
        continuous_const).mem_nhds (show |x 2| < 1 by simp [hx])
    filter_upwards [h1, h2] with y hy hy2
    obtain ⟨h3, h4⟩ := abs_lt.1 hy2
    have h5 : modelField n τ (planeCoord y) = hopfDir 1 (p y) := by
      rw [modelField, if_pos (by linarith), modelInner, modelCut_eq_one hy.le, mul_one]
    ext i
    fin_cases i
    · simp [screwMap, rampAngle, min_eq_right h4.le, max_eq_right h3.le]
    · simp [screwMap, h5, hopfDir]
    · simp [screwMap, h5, hopfDir]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_add 1).const_mul
      (Real.pi / 2)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [modelSlope_apply]
  · refine (hmul hre (by simp [hp0])).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [modelSlope_apply]
  · refine (hmul him (by simp [hp0])).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [modelSlope_apply]

/-- Far away a point is far from the axis or from the plane. -/
theorem le_norm_or_le_abs {R : ℝ} (hR : 0 ≤ R) {x : VecThree}
    (hx : x ∉ Metric.closedBall (0 : VecThree) (R + 1)) : R ≤ ‖planeCoord x‖ ∨ 1 ≤ |x 2| := by
  by_contra! h
  refine hx (mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by linarith)).2)
  have h3 : ‖x‖ ^ 2 = ‖planeCoord x‖ ^ 2 + |x 2| ^ 2 := by
    rw [norm_sq_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, planeCoord_apply]
    ring
  have h4 := norm_nonneg (planeCoord x)
  have h5 := abs_nonneg (x 2)
  rw [h3]
  nlinarith [h.1, h.2]

/-- Before `-1` the angle is zero. -/
theorem rampAngle_of_le {s : ℝ} (hs : s ≤ -1) : rampAngle s = 0 := by
  simp [rampAngle, min_eq_right (hs.trans (by norm_num : (-1 : ℝ) ≤ 1)), max_eq_left hs]

/-- After one the angle is `π`. -/
theorem rampAngle_of_ge {s : ℝ} (hs : 1 ≤ s) : rampAngle s = Real.pi := by
  rw [rampAngle, min_eq_left hs]
  norm_num

/-- A turn is one off a ball. -/
theorem screw_eq_one_of_notMem {a : ℝ → ℝ} {u : VecThree → VecThree} {R : ℝ} (hR : 0 ≤ R)
    (ha0 : ∀ s ≤ -1, a s = 0) (ha1 : ∀ s, 1 ≤ s → a s = Real.pi)
    (hu : ∀ x, R ≤ ‖planeCoord x‖ → u x = -EuclideanSpace.single 0 1) {x : VecThree}
    (hx : x ∉ Metric.closedBall (0 : VecThree) (R + 1)) : screw (a (x 2)) (u x) = 1 := by
  rcases le_norm_or_le_abs hR hx with h | h
  · rw [hu _ h, screw_neg_single]
  · refine screw_of_sin_eq_zero ?_ _
    rcases le_abs'.1 h with h2 | h2
    · rw [ha0 _ h2, Real.sin_zero]
    · rw [ha1 _ h2, Real.sin_pi]

/-- **The number of the model.** -/
theorem hasLocalNumber_model (hτ : ∀ z, ‖τ z‖ = ‖z‖) {δ : SignType} (hδ : ∀ m, (τ m).re *
    (τ (m * Complex.I)).im - (τ m).im * (τ (m * Complex.I)).re = δ * Complex.normSq m)
    (hδ0 : δ ≠ 0) :
    HasLocalNumber (fun x => rotor (screw (rampAngle (x 2)) (modelField n τ (planeCoord x))))
      (4 * (δ * n)) := by
  obtain ⟨S, hS, hSr⟩ := exists_roots n
  have hfield := isDiscField_modelField (n := n) hτ
  have hset : screwSet (fun x => rampAngle (x 2)) (fun x => modelField n τ (planeCoord x)) =
      {x | x 2 = 0 ∧ planeCoord x ∈ S} := by
    ext x
    exact and_congr (cos_rampAngle_eq_zero_iff _) ((modelField_eq_single_iff hτ).trans (hSr _).symm)
  have hcont : Continuous fun x : VecThree => rampAngle (x 2) := by
    unfold rampAngle
    fun_prop
  have hdet : ∀ x ∈ screwSet (fun x => rampAngle (x 2)) (fun x => modelField n τ (planeCoord x)),
      SignType.sign (fderiv ℝ (screwMap (fun x => rampAngle (x 2))
        fun x => modelField n τ (planeCoord x)) x).det = δ := fun x hx => by
    rw [hset] at hx
    have hz := (hSr _).1 hx.2
    have hn : n ≠ 0 := hS ▸ Finset.card_ne_zero_of_mem hx.2
    have hz0 : planeCoord x ≠ 0 ∧ (n : ℂ) ≠ 0 := by
      refine ⟨fun h => ?_, Nat.cast_ne_zero.2 hn⟩
      rw [h, zero_pow hn] at hz
      exact (modelConst_pos n).ne (by exact_mod_cast hz)
    have h1 : 0 < 2 * Real.pi * Complex.normSq (n * planeCoord x ^ (n - 1)) :=
      mul_pos (by positivity) (Complex.normSq_pos.2 (mul_ne_zero hz0.2 (pow_ne_zero _ hz0.1)))
    rw [(hasFDerivAt_model hx.1 hz).fderiv, det_modelSlope hδ, sign_mul, sign_pos h1, one_mul]
    cases δ <;> simp
  have hu : Continuous fun x => modelField n τ (planeCoord x) :=
    hfield.continuous.comp planeCoord.continuous
  have hU : IsOpen {x : VecThree | ‖planeCoord x‖ < 3 / 4 ∧ |x 2| < 1} :=
    (isOpen_lt planeCoord.continuous.norm continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)
  have h := hasLocalNumber_screw hcont hu (fun x => hfield.norm_eq _)
    (isCompact_closedBall (0 : VecThree) (2 + 1))
    (fun x hx => screw_eq_one_of_notMem zero_le_two (fun s => rampAngle_of_le)
      (fun s => rampAngle_of_ge) (fun x => hfield.far _) hx) hU ?_ ?_ ?_ fun x hx => ?_
  · have hcount : screwCount (fun x => rampAngle (x 2)) (fun x => modelField n τ (planeCoord x)) =
        δ * n := by
      classical
      have hi : Function.Injective fun z : ℂ => (!₂[z.re, z.im, 0] : VecThree) := fun z w h =>
        Complex.ext (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1)
      have hT : screwSet (fun x => rampAngle (x 2)) (fun x => modelField n τ (planeCoord x)) =
          (S.image fun z : ℂ => (!₂[z.re, z.im, 0] : VecThree) : Finset VecThree) := by
        rw [hset]
        ext x
        simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨planeCoord x, h2, ?_⟩
          ext i
          fin_cases i <;> simp [planeCoord_apply, h1]
        · rintro ⟨z, hz, rfl⟩
          exact ⟨by simp, hz⟩
      rw [screwCount, hT, finsum_mem_coe_finset, Finset.sum_congr rfl fun x hx => by
        rw [hdet x (hT ▸ Finset.mem_coe.2 hx)], Finset.sum_const,
        Finset.card_image_of_injective _ hi, hS]
      simp [mul_comm]
    rw [hcount] at h
    convert h using 2
    push_cast
    cases δ <;> simp
  · refine (contDiff_const.mul (contDiff_const.add
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff) : ContDiff ℝ ∞ fun x : VecThree =>
        Real.pi / 2 * (1 + x 2)).contDiffOn.congr fun x hx => ?_
    obtain ⟨h3, h4⟩ := abs_lt.1 hx.2
    rw [rampAngle, min_eq_right h4.le, max_eq_right h3.le]
  · refine (contDiff_hopfDir_one.comp (τ.contDiff.comp ((planeCoord.contDiff.pow n).sub
      (contDiff_const (c := (modelConst n : ℂ)))))).contDiffOn.congr fun x hx => ?_
    rw [modelField, if_pos (by linarith [hx.1]), modelInner, modelCut_eq_one hx.1.le, mul_one]
    rfl
  · rw [hset]
    intro x hx
    have h1 := norm_root_lt zero_le_one le_rfl (n := n) (z := planeCoord x)
      (by rw [mul_one]; exact (hSr _).1 hx.2)
    exact ⟨by linarith, by simp [hx.1]⟩
  · rw [← sign_ne_zero, hdet x hx]
    exact hδ0

/-- Homotopic screws have the same number. -/
theorem HasLocalNumber.screw_congr {a : unitInterval × VecThree → ℝ}
    {u : unitInterval × VecThree → VecThree} {K : Set VecThree} {c : ℝ} (ha : Continuous a)
    (hu : Continuous u) (hu1 : ∀ q, ‖u q‖ = 1) (hK : IsCompact K)
    (h1 : ∀ t, ∀ x ∉ K, screw (a (t, x)) (u (t, x)) = 1)
    (h : HasLocalNumber (fun x => rotor (screw (a (0, x)) (u (0, x)))) c) :
    HasLocalNumber (fun x => rotor (screw (a (1, x)) (u (1, x)))) c := by
  refine h.congr ⟨fun q => rotor (screw (a q) (u q)), K, hK, subset_univ K,
    continuous_rotor.comp (continuous_screw ha hu), fun q => det_rotor_pos fun h0 => ?_,
    fun t x hx => (congrArg rotor (h1 t x hx)).trans rotor_one, fun x => rfl, fun x => rfl⟩
  have h2 := normSq_screw (hu1 q) (a q)
  rw [h0, map_zero] at h2
  exact zero_ne_one h2

/-- The last two coordinates of a direction with a coordinate of norm one. -/
theorem lastTwo_hopfDir_one {p : ℂ} (hp : ‖p‖ = 1) : lastTwo (hopfDir 1 p) = p := by
  have h : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp, one_pow]
  apply Complex.ext
  · simp [lastTwo, hopfDir, h]
    ring
  · simp [lastTwo, hopfDir, h]
    ring

/-- A field of the class is one for every larger radius. -/
theorem IsDiscField.mono {v : ℂ → VecThree} {R R' : ℝ} (hv : IsDiscField v R) (h : R ≤ R') :
    IsDiscField v R' :=
  ⟨hv.continuous, hv.norm_eq, hv.inside, hv.outside, fun z hz => hv.far z (h.trans hz)⟩

/-- **The number of a full turn across a disc** about a field of directions is four times the
winding number of the last two coordinates of the field along the boundary of the disc. -/
theorem hasLocalNumber_discField {v : ℂ → VecThree} {R : ℝ} (hv : IsDiscField v R) (hR : 2 ≤ R)
    {w : ℤ} {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.sphere 0 1))
    (hw : ∀ z ∈ Metric.sphere 0 1,
      lastTwo (v z) = ‖lastTwo (v z)‖ * (Complex.exp (g z * Complex.I) * z ^ w)) :
    HasLocalNumber (fun x => rotor (screw (rampAngle (x 2)) (v (planeCoord x)))) (4 * w) := by
  obtain ⟨n, τ, δ, hτ, hδ, hδ0, hpow, hnum⟩ : ∃ (n : ℕ) (τ : ℂ →L[ℝ] ℂ) (δ : SignType),
      (∀ z, ‖τ z‖ = ‖z‖) ∧ (∀ m, (τ m).re * (τ (m * Complex.I)).im -
        (τ m).im * (τ (m * Complex.I)).re = δ * Complex.normSq m) ∧ δ ≠ 0 ∧
          (∀ z : ℂ, ‖z‖ = 1 → τ (z ^ n) = z ^ w) ∧ (δ * n : ℝ) = w := by
    rcases le_total 0 w with h | h
    · refine ⟨w.toNat, ContinuousLinearMap.id ℝ ℂ, 1, fun z => rfl, fun m => ?_, one_ne_zero,
        fun z hz => ?_, ?_⟩
      · simp [Complex.normSq_apply]
      · rw [ContinuousLinearMap.id_apply, ← zpow_natCast, Int.toNat_of_nonneg h]
      · have h1 : (w.toNat : ℝ) = w := by exact_mod_cast Int.toNat_of_nonneg h
        rw [h1]
        simp
    · refine ⟨(-w).toNat, Complex.conjCLE.toContinuousLinearMap, -1, fun z => by simp, fun m => ?_,
        by decide, fun z hz => ?_, ?_⟩
      · simp [Complex.normSq_apply]
        ring
      · show conj (z ^ (-w).toNat) = z ^ w
        rw [map_pow, ← Complex.inv_eq_conj hz, inv_pow, ← zpow_natCast,
          Int.toNat_of_nonneg (neg_nonneg.2 h), zpow_neg, inv_inv]
      · have h1 : ((-w).toNat : ℝ) = -w := by
          exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.2 h)
        rw [h1]
        simp
  have hm := (isDiscField_modelField (n := n) hτ).mono hR
  obtain ⟨V, hV, hV1, hVf, hV0, hV1'⟩ := hm.exists_path hv hR hg fun z hz => by
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have h1 : lastTwo (modelField n τ z) = z ^ w := by
      rw [modelField, if_pos hz1.le, modelInner_of_norm_eq_one hz1, hpow z hz1]
      exact lastTwo_hopfDir_one (by rw [norm_zpow, hz1, one_zpow])
    rw [h1, norm_zpow, hz1, one_zpow, Complex.ofReal_one, one_mul, ← hw z hz]
  have h := HasLocalNumber.screw_congr (a := fun q => rampAngle (q.2 2))
    (u := fun q => V (q.1, planeCoord q.2)) (c := 4 * w) ?_ ?_ (fun q => hV1 _)
    (isCompact_closedBall (0 : VecThree) (R + 1)) (fun t x hx =>
      screw_eq_one_of_notMem (u := fun x => V (t, planeCoord x)) (zero_le_two.trans hR)
        (fun s => rampAngle_of_le) (fun s => rampAngle_of_ge) (fun x => hVf t _) hx) ?_
  · simpa only [hV1'] using h
  · unfold rampAngle
    fun_prop
  · exact hV.comp (continuous_fst.prodMk (planeCoord.continuous.comp continuous_snd))
  · simp only [hV0]
    have h2 := hasLocalNumber_model (n := n) hτ hδ hδ0
    rwa [hnum] at h2

/-- **The number of a full turn across a disc**, for an angle which grows from zero to `π` and a
direction which may change across the disc. -/
theorem hasLocalNumber_turn {a : ℝ → ℝ} {u : VecThree → VecThree} {R : ℝ} {w : ℤ} {g : ℂ → ℝ}
    (ha : Continuous a) (ha0 : ∀ s ≤ -1, a s = 0) (ha1 : ∀ s, 1 ≤ s → a s = Real.pi)
    (hu : Continuous u) (hu1 : ∀ x, ‖u x‖ = 1) (hin : ∀ x, ‖planeCoord x‖ ≤ 1 → u x 0 ≠ -1)
    (hout : ∀ x, 1 ≤ ‖planeCoord x‖ → u x 0 ≠ 1) (hR : 2 ≤ R)
    (hfar : ∀ x, R ≤ ‖planeCoord x‖ → u x = -EuclideanSpace.single 0 1)
    (hg : ContinuousOn g (Metric.sphere 0 1))
    (hw : ∀ z ∈ Metric.sphere (0 : ℂ) 1, lastTwo (u !₂[z.re, z.im, 0]) =
      ‖lastTwo (u !₂[z.re, z.im, 0])‖ * (Complex.exp (g z * Complex.I) * z ^ w)) :
    HasLocalNumber (fun x => rotor (screw (a (x 2)) (u x))) (4 * w) := by
  have hplane : ∀ z : ℂ, ∀ s : ℝ, planeCoord !₂[z.re, z.im, s] = z := fun z s => rfl
  have hv : IsDiscField (fun z => u !₂[z.re, z.im, 0]) R := by
    refine ⟨hu.comp ?_, fun z => hu1 _, fun z hz => hin _ hz, fun z hz => hout _ hz,
      fun z hz => hfar _ hz⟩
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [Complex.continuous_re, Complex.continuous_im, continuous_const]
  have h := HasLocalNumber.screw_congr (c := 4 * w)
    (a := fun q => (1 - (q.1 : ℝ)) * rampAngle (q.2 2) + (q.1 : ℝ) * a (q.2 2))
    (u := fun q => u !₂[q.2 0, q.2 1, (q.1 : ℝ) * q.2 2]) ?_ (hu.comp ?_) (fun q => hu1 _)
    (isCompact_closedBall (0 : VecThree) (R + 1)) (fun t x hx => ?_) ?_
  · have hx : ∀ x : VecThree, (!₂[x 0, x 1, x 2] : VecThree) = x := fun x => by
      ext i
      fin_cases i <;> rfl
    simpa [hx] using h
  · unfold rampAngle
    fun_prop
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · exact screw_eq_one_of_notMem (a := fun s => (1 - (t : ℝ)) * rampAngle s + (t : ℝ) * a s)
      (u := fun x => u !₂[x 0, x 1, (t : ℝ) * x 2]) (zero_le_two.trans hR)
      (fun s hs => by simp [rampAngle_of_le hs, ha0 s hs])
      (fun s hs => by
        simp only [rampAngle_of_ge hs, ha1 s hs]
        ring) (fun x hx => hfar _ hx) hx
  · simpa [planeCoord_apply] using hasLocalNumber_discField hv hR hg hw

end FurtherProofs.KuperbergFramed

end
