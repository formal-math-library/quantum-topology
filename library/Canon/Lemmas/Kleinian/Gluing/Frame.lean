/-
The normalised frame at a point of a univalent image of the half-plane.
-/
import Canon.Lemmas.Kleinian.Deformation.Pullback
import Canon.Lemmas.Kleinian.Univalent.HalfPlane
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The normalised frame at a point

Let `h` be univalent on the upper half-plane and `τ` a point of it.  The affine map which takes `0`
to `h τ` and scales by the derivative at `0` of `h` in the disc chart about `τ` turns the image into
`f '' ball 0 1` with `f 0 = 0` and `f' 0 = 1`.  A quadratic differential is divided by its value
at `h τ`, and a coefficient is turned by the phase of that value, so that the loss
`‖φ‖ - Re (μ φ)` is divided by a positive number; transformations are conjugated by the affine map.
Bounds on hyperbolic balls and on small Euclidean discs about `τ` become bounds in the frame.

## Main definitions

* `Kleinian.Gluing.frameScale`, `Kleinian.Gluing.toFrame`, `Kleinian.Gluing.frameChart`,
  `Kleinian.Gluing.frameForm`, `Kleinian.Gluing.frameCoefficient`,
  `Kleinian.Gluing.frameConj`: the frame.

## Main results

* `Kleinian.Gluing.exists_norm_frameForm_le`: the sup bound on smaller discs.
* `Kleinian.Gluing.exists_setLIntegral_frameLoss_le`: the loss on smaller discs.
* `Kleinian.Gluing.exists_setLIntegral_ball_frameLoss_le`: the loss on small Euclidean discs.
* `Kleinian.Gluing.frameCoefficient_eq_beltramiPullback`: invariance of the coefficient.
* `Kleinian.Gluing.norm_discShift_discCoord`: displacements in the frame.
-/

open Complex Metric Set MeasureTheory Function Filter Topology Kleinian.Deformation
  Kleinian.Univalent
open scoped UpperHalfPlane ComplexConjugate ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

variable {h k φ μ : ℂ → ℂ} {τ σ : ℍ} {v z : ℂ}

/-- The derivative at the centre of `h` in the disc chart about `τ`. -/
def frameScale (h : ℂ → ℂ) (τ : ℍ) : ℂ := 2 * τ.im * I * deriv h τ

/-- The coordinate of the frame at `h τ`. -/
def toFrame (h : ℂ → ℂ) (τ : ℍ) (z : ℂ) : ℂ := (z - h τ) / frameScale h τ

/-- A univalent map `k` of the half-plane, in the disc chart about `σ` and in the frame of `h`
at `τ`. -/
def frameChart (h : ℂ → ℂ) (τ : ℍ) (k : ℂ → ℂ) (σ : ℍ) : ℂ → ℂ :=
  toFrame h τ ∘ k ∘ discChart σ

/-- The differential in the frame, one at the centre. -/
def frameForm (h : ℂ → ℂ) (τ : ℍ) (φ : ℂ → ℂ) (v : ℂ) : ℂ :=
  φ (h τ + frameScale h τ * v) / φ (h τ)

/-- The coefficient in the frame. -/
def frameCoefficient (h : ℂ → ℂ) (τ : ℍ) (φ μ : ℂ → ℂ) (v : ℂ) : ℂ :=
  μ (h τ + frameScale h τ * v) * (φ (h τ) / (‖φ (h τ)‖ : ℂ))

theorem isOpen_upperHalf : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem norm_frameScale (h : ℂ → ℂ) (τ : ℍ) :
    ‖frameScale h τ‖ = 2 * (τ.im * ‖deriv h τ‖) := by
  simp [frameScale, abs_of_pos τ.im_pos]
  ring

theorem frameScale_ne_zero (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im}) (τ : ℍ) : frameScale h τ ≠ 0 := by
  simp [frameScale, τ.im_ne_zero,
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_upperHalf hd hi τ.im_pos]

theorem add_mul_toFrame (ha : frameScale h τ ≠ 0) (z : ℂ) :
    h τ + frameScale h τ * toFrame h τ z = z := by
  rw [toFrame, mul_div_cancel₀ _ ha]
  ring

theorem frameScale_eq_deriv (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (τ : ℍ) :
    HasDerivAt (h ∘ discChart τ) (frameScale h τ) 0 := by
  refine ((hd.differentiableAt (isOpen_upperHalf.mem_nhds τ.im_pos)).hasDerivAt.comp_of_eq 0
    (hasDerivAt_discChart τ (by simp)) (discChart_zero τ).symm).congr_deriv ?_
  simp [frameScale]
  ring

/-- A univalent map of the half-plane is a univalent map of the disc in the frame. -/
theorem differentiableOn_frameChart (hk : DifferentiableOn ℂ k {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ (frameChart h τ k σ) (ball 0 1) :=
  ((hk.comp (fun _ hu => (hasDerivAt_discChart σ
    (mem_ball_zero_iff.1 hu)).differentiableAt.differentiableWithinAt)
      (mapsTo_discChart σ)).sub_const _).div_const _

theorem injOn_frameChart (ha : frameScale h τ ≠ 0) (hk : InjOn k {z : ℂ | 0 < z.im}) :
    InjOn (frameChart h τ k σ) (ball 0 1) := fun u hu u' hu' he =>
  injOn_discChart σ hu hu' <| hk (mapsTo_discChart σ hu) (mapsTo_discChart σ hu') <| by
    simpa [frameChart, toFrame, div_left_inj' ha] using he

/-- A map through `h τ` is centred in the frame. -/
theorem frameChart_zero (hσ : k σ = h τ) : frameChart h τ k σ 0 = 0 := by
  simp [frameChart, toFrame, discChart_zero, hσ]

/-- The value in the frame of a point with given disc coordinate. -/
theorem frameChart_discCoord (w : ℍ) :
    frameChart h τ k σ (discCoord σ w) = toFrame h τ (k w) := by
  rw [frameChart, Function.comp_apply, Function.comp_apply, discChart_discCoord]

theorem image_frameChart :
    frameChart h τ k σ '' ball 0 1 = toFrame h τ '' (k '' {z : ℂ | 0 < z.im}) := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨_, mapsTo_discChart σ hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, discCoord_mem_ball σ ⟨z, hz⟩, frameChart_discCoord ⟨z, hz⟩⟩

/-- The derivative at the centre is one. -/
theorem deriv_frameChart_self (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im}) (τ : ℍ) : deriv (frameChart h τ h τ) 0 = 1 :=
  (((frameScale_eq_deriv hd τ).sub_const (h τ)).div_const (frameScale h τ)).deriv.trans
    (div_self (frameScale_ne_zero hd hi τ))

/-- The image in the frame contains the disc of radius `1 / 320`. -/
theorem ball_subset_image_frameChart (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im}) (τ : ℍ) :
    ball (0 : ℂ) (1 / 320) ⊆ frameChart h τ h τ '' ball 0 1 := by
  have hsub := ball_subset_image (differentiableOn_frameChart (h := h) (τ := τ) (σ := τ) hd)
    (injOn_frameChart (frameScale_ne_zero hd hi τ) hi)
  simpa [frameChart_zero (k := h) (σ := τ) rfl, deriv_frameChart_self hd hi τ] using hsub

theorem frameForm_zero (hφ : φ (h τ) ≠ 0) : frameForm h τ φ 0 = 1 := by
  simp [frameForm, hφ]

theorem differentiableOn_frameForm {V : Set ℂ} (hφ : DifferentiableOn ℂ φ V)
    (ha : frameScale h τ ≠ 0) : DifferentiableOn ℂ (frameForm h τ φ) (toFrame h τ '' V) := by
  refine (hφ.comp (by fun_prop) ?_).div_const _
  rintro _ ⟨z, hz, rfl⟩
  show h τ + frameScale h τ * toFrame h τ z ∈ V
  rwa [add_mul_toFrame ha]

/-- The coefficient in the frame has the same bound. -/
theorem norm_frameCoefficient_le {b : ℝ} (hμ : ∀ z, ‖μ z‖ ≤ b) (v : ℂ) :
    ‖frameCoefficient h τ φ μ v‖ ≤ b := by
  rw [frameCoefficient, norm_mul, norm_div, norm_real, norm_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)).trans (hμ _)

theorem measurable_frameCoefficient (hμ : Measurable μ) :
    Measurable (frameCoefficient h τ φ μ) :=
  (hμ.comp (by fun_prop)).mul_const _

/-- The loss in the frame is the loss over the absolute value at the centre. -/
theorem loss_frame (hφ : φ (h τ) ≠ 0) (v : ℂ) :
    ‖frameForm h τ φ v‖ - (frameCoefficient h τ φ μ v * frameForm h τ φ v).re =
      (‖φ (h τ + frameScale h τ * v)‖ -
        (μ (h τ + frameScale h τ * v) * φ (h τ + frameScale h τ * v)).re) / ‖φ (h τ)‖ := by
  rw [sub_div, frameForm, frameCoefficient, norm_div, ← div_ofReal_re]
  congr 2
  field_simp

/-- Integrals in the frame are integrals in the plane over the square of the scale. -/
theorem setLIntegral_toFrame (ha : frameScale h τ ≠ 0) {S : Set ℂ} (hS : MeasurableSet S)
    (F : ℂ → ℝ≥0∞) :
    ∫⁻ v in S, F (h τ + frameScale h τ * v) = ENNReal.ofReal (‖frameScale h τ‖ ^ 2)⁻¹ *
      ∫⁻ z in (fun v => h τ + frameScale h τ * v) '' S, F z := by
  have hder : ∀ v ∈ S, HasFDerivWithinAt (fun v => h τ + frameScale h τ * v)
      ((ContinuousLinearMap.toSpanSingleton ℂ (frameScale h τ)).restrictScalars ℝ) S v :=
    fun v _ => ((((hasDerivAt_id v).const_mul _).const_add _).congr_deriv
      (mul_one _)).hasFDerivAt.restrictScalars ℝ |>.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hder
    fun x _ y _ hxy => by simpa [ha] using hxy]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, Algebra.norm_complex_apply, normSq_eq_norm_sq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  simp [ha, LinearMap.det_ring]

/-- A set of the frame whose part in the plane has small loss has small loss in the frame. -/
theorem setLIntegral_frameLoss_le (ha : frameScale h τ ≠ 0) (hφ : φ (h τ) ≠ 0) {S T : Set ℂ}
    (hS : MeasurableSet S) (hST : ∀ v ∈ S, h τ + frameScale h τ * v ∈ T) {c : ℝ}
    (hT : ∫⁻ z in T, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤
      ENNReal.ofReal (c * (τ.im ^ 2 * ‖deriv h τ‖ ^ 2 * ‖φ (h τ)‖))) :
    ∫⁻ v in S, ENNReal.ofReal
        (‖frameForm h τ φ v‖ - (frameCoefficient h τ φ μ v * frameForm h τ φ v).re) ≤
      ENNReal.ofReal (c / 4) := by
  have hn : 0 < ‖φ (h τ)‖ := norm_pos_iff.2 hφ
  simp only [loss_frame hφ]
  rw [setLIntegral_toFrame ha hS fun z => ENNReal.ofReal ((‖φ z‖ - (μ z * φ z).re) / ‖φ (h τ)‖)]
  simp only [div_eq_inv_mul _ ‖φ (h τ)‖, ENNReal.ofReal_mul (inv_nonneg.2 hn.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (mul_le_mul_right
    ((lintegral_mono_set (image_subset_iff.2 hST)).trans hT) _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs : τ.im * ‖deriv h τ‖ ≠ 0 := by
    have := norm_ne_zero_iff.2 ha
    rw [norm_frameScale] at this
    exact right_ne_zero_of_mul this
  rw [norm_frameScale]
  field_simp [τ.im_ne_zero, (mul_ne_zero_iff.1 hs).2, hn.ne']
  ring

/-- **The sup bound.** A bound of the density of a differential on hyperbolic balls about `τ` by
its value at `τ` bounds the differential in the frame on every smaller disc. -/
theorem exists_norm_frameForm_le {r : ℝ} (hr : r < 1) :
    ∃ R c : ℝ, 0 < c ∧ ∀ (h φ : ℂ → ℂ) (τ : ℍ) (C : ℝ), DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      InjOn h {z : ℂ | 0 < z.im} → φ (h τ) ≠ 0 →
      (∀ w : ℍ, dist w τ ≤ R → w.im ^ 2 * ‖deriv h w‖ ^ 2 * ‖φ (h w)‖ ≤
        C * (τ.im ^ 2 * ‖deriv h τ‖ ^ 2 * ‖φ (h τ)‖)) →
      ∀ u ∈ closedBall (0 : ℂ) r,
        ‖frameForm h τ φ (frameChart h τ h τ u)‖ ≤ c * C := by
  set R := 2 * Real.artanh (max r 0)
  obtain ⟨C₁, hC₁, hle⟩ := exists_forall_le_of_dist_le R
  refine ⟨R, C₁ ^ 2, by positivity, fun h φ τ C hd hi hφ hC u hu => ?_⟩
  rw [mem_closedBall_zero_iff] at hu
  have ha := frameScale_ne_zero hd hi τ
  set w : ℍ := ⟨discChart τ u, mapsTo_discChart τ (mem_ball_zero_iff.2 (hu.trans_lt hr))⟩
  have hwτ : dist w τ ≤ R := by
    have h1 : Real.tanh (dist w τ / 2) ≤ max r 0 := by
      rw [← norm_discCoord, discCoord_discChart τ (mem_ball_zero_iff.2 (hu.trans_lt hr))]
      exact hu.trans (le_max_left _ _)
    have h2 := Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right r 0), max_lt hr one_pos⟩ |>.2 h1
    rw [Real.artanh_tanh] at h2
    show dist w τ ≤ 2 * Real.artanh (max r 0)
    linarith
  have hS : 0 < τ.im * ‖deriv h τ‖ := by
    have := norm_pos_iff.2 ha
    rw [norm_frameScale] at this
    linarith
  have hinv := (hle h hd hi w τ (by rwa [dist_comm])).2
  have hw := hC w hwτ
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((by positivity : (0:ℝ) ≤ _).trans hw)
    (by
      have : 0 < ‖φ (h τ)‖ := norm_pos_iff.2 hφ
      rw [← mul_pow]; positivity)
  have hkey : (τ.im * ‖deriv h τ‖) ^ 2 * ‖φ (h w)‖ ≤
      (τ.im * ‖deriv h τ‖) ^ 2 * (C₁ ^ 2 * C * ‖φ (h τ)‖) :=
    calc (τ.im * ‖deriv h τ‖) ^ 2 * ‖φ (h w)‖
        ≤ (C₁ * (w.im * ‖deriv h w‖)) ^ 2 * ‖φ (h w)‖ := by gcongr
      _ = C₁ ^ 2 * (w.im ^ 2 * ‖deriv h w‖ ^ 2 * ‖φ (h w)‖) := by ring
      _ ≤ C₁ ^ 2 * (C * (τ.im ^ 2 * ‖deriv h τ‖ ^ 2 * ‖φ (h τ)‖)) := by gcongr
      _ = (τ.im * ‖deriv h τ‖) ^ 2 * (C₁ ^ 2 * C * ‖φ (h τ)‖) := by ring
  rw [frameForm, frameChart, Function.comp_apply, add_mul_toFrame ha, Function.comp_apply,
    norm_div, div_le_iff₀ (norm_pos_iff.2 hφ)]
  exact le_of_mul_le_mul_left hkey (by positivity)

/-- **The loss on smaller discs.** A bound of the loss on the image of a hyperbolic ball about `τ`
by the density at `τ` bounds it in the frame on a smaller disc. -/
theorem exists_setLIntegral_frameLoss_le {r : ℝ} (hr : r < 1) :
    ∃ R : ℝ, ∀ (h φ μ : ℂ → ℂ) (τ : ℍ) (c : ℝ), DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      InjOn h {z : ℂ | 0 < z.im} → φ (h τ) ≠ 0 →
      ∫⁻ z in (fun w : ℍ => h w) '' ball τ R, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤
        ENNReal.ofReal (c * (τ.im ^ 2 * ‖deriv h τ‖ ^ 2 * ‖φ (h τ)‖)) →
      ∫⁻ v in frameChart h τ h τ '' ball 0 r, ENNReal.ofReal
          (‖frameForm h τ φ v‖ - (frameCoefficient h τ φ μ v * frameForm h τ φ v).re) ≤
        ENNReal.ofReal (c / 4) := by
  refine ⟨2 * Real.artanh (max r 0) + 1, fun h φ μ τ c hd hi hφ hc => ?_⟩
  have ha := frameScale_ne_zero hd hi τ
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.le
  refine setLIntegral_frameLoss_le ha hφ (measurableSet_ball.image_of_continuousOn_injOn
    ((differentiableOn_frameChart hd).continuousOn.mono hsub)
    ((injOn_frameChart ha hi).mono hsub)) ?_ hc
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨⟨discChart τ u, mapsTo_discChart τ (hsub hu)⟩, ?_, ?_⟩
  · rw [mem_ball]
    have h1 : Real.tanh (dist (⟨discChart τ u, mapsTo_discChart τ (hsub hu)⟩ : ℍ) τ / 2) ≤
        max r 0 := by
      rw [← norm_discCoord, discCoord_discChart τ (hsub hu)]
      exact (mem_ball_zero_iff.1 hu).le.trans (le_max_left _ _)
    have h2 := Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right r 0), max_lt hr one_pos⟩ |>.2 h1
    rw [Real.artanh_tanh] at h2
    linarith
  · rw [frameChart, Function.comp_apply, add_mul_toFrame ha]
    rfl

/-- **The loss on small discs.** Bounds of the loss by the squared radius on small Euclidean discs
about `τ`, and on one hyperbolic ball, bound it by the squared radius on the discs about the
centre of the frame of radius at most `1 / 640`. -/
theorem exists_setLIntegral_ball_frameLoss_le :
    ∃ R : ℝ, ∀ (h φ μ : ℂ → ℂ) (τ : ℍ) (K C : ℝ), DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      InjOn h {z : ℂ | 0 < z.im} → φ (h τ) ≠ 0 → 0 ≤ K → 0 ≤ C →
      (∀ ρ ∈ Ioc 0 (τ.im / 2),
        ∫⁻ z in h '' ball (τ : ℂ) ρ, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤
          ENNReal.ofReal (K * (ρ / τ.im) ^ 2 * (τ.im ^ 2 * ‖deriv h τ‖ ^ 2 * ‖φ (h τ)‖))) →
      ∫⁻ z in (fun w : ℍ => h w) '' ball τ R, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤
        ENNReal.ofReal (C * (τ.im ^ 2 * ‖deriv h τ‖ ^ 2 * ‖φ (h τ)‖)) →
      ∀ ρ ∈ Ioc (0 : ℝ) (1 / 640),
        ∫⁻ v in ball (0 : ℂ) ρ, ENNReal.ofReal
            (‖frameForm h τ φ v‖ - (frameCoefficient h τ φ μ v * frameForm h τ φ v).re) ≤
          ENNReal.ofReal (2560 ^ 2 * (K + C) * ρ ^ 2) := by
  refine ⟨2 * Real.artanh (1 / 2) + 1, fun h φ μ τ K C hd hi hφ hK hC hsmall hball ρ hρ => ?_⟩
  have ha := frameScale_ne_zero hd hi τ
  set f := frameChart h τ h τ
  have hpre : ∀ v ∈ ball (0 : ℂ) ρ, ∃ u ∈ ball (0 : ℂ) 1, ‖u‖ < 320 * ρ ∧ f u = v := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := ball_subset_image_frameChart hd hi τ
      (ball_subset_ball (by linarith [hρ.2] : ρ ≤ 1 / 320) hv)
    have h1 := mul_norm_le_norm_sub (differentiableOn_frameChart (h := h) (τ := τ) (σ := τ) hd)
      (injOn_frameChart ha hi) hu
    rw [deriv_frameChart_self hd hi τ, norm_one, one_mul, frameChart_zero rfl, sub_zero] at h1
    exact ⟨u, hu, h1.trans_lt (by linarith [mem_ball_zero_iff.1 hv]), rfl⟩
  have himg : ∀ u, h τ + frameScale h τ * f u = h (discChart τ u) := fun u => by
    simp only [f, frameChart, Function.comp_apply, add_mul_toFrame ha]
  rcases le_or_gt ρ (1 / 2560) with hρ' | hρ'
  · refine (setLIntegral_frameLoss_le ha hφ measurableSet_ball ?_
      (hsmall (τ.im * (1280 * ρ)) ⟨by have := τ.im_pos; have := hρ.1; positivity,
        by nlinarith [τ.im_pos]⟩)).trans (ENNReal.ofReal_le_ofReal ?_)
    · intro v hv
      obtain ⟨u, hu, hun, rfl⟩ := hpre v hv
      refine ⟨discChart τ u, ?_, (himg u).symm⟩
      have hu2 : ‖u‖ ≤ 1 / 2 := by linarith
      have hden : 1 / 2 ≤ ‖1 - u‖ := by
        linarith [norm_sub_norm_le (1 : ℂ) u, norm_one (α := ℂ)]
      have he : discChart τ u - τ = 2 * τ.im * I * u / (1 - u) := by
        rw [discChart, div_sub' (one_sub_ne_zero (mem_ball_zero_iff.1 hu))]
        congr 1
        linear_combination u * (Complex.sub_conj (τ : ℂ)).trans
          (by rw [UpperHalfPlane.coe_im]; push_cast; ring : _ = 2 * (τ.im : ℂ) * I)
      rw [mem_ball_iff_norm, he, norm_div, norm_mul, norm_mul, norm_mul, norm_I, norm_real,
        Real.norm_of_nonneg τ.im_pos.le, Complex.norm_ofNat, mul_one,
        div_lt_iff₀ (by linarith)]
      calc 2 * τ.im * ‖u‖ < 2 * τ.im * (320 * ρ) :=
            mul_lt_mul_of_pos_left hun (by linarith [τ.im_pos])
        _ = τ.im * (1280 * ρ) * (1 / 2) := by ring
        _ ≤ τ.im * (1280 * ρ) * ‖1 - u‖ :=
            mul_le_mul_of_nonneg_left hden (by have := τ.im_pos; have := hρ.1; positivity)
    · rw [mul_div_cancel_left₀ _ τ.im_ne_zero]
      nlinarith [mul_nonneg hK (sq_nonneg ρ), mul_nonneg hC (sq_nonneg ρ)]
  · refine (setLIntegral_frameLoss_le ha hφ measurableSet_ball ?_ hball).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · intro v hv
      obtain ⟨u, hu, hun, rfl⟩ := hpre v hv
      refine ⟨⟨discChart τ u, mapsTo_discChart τ hu⟩, ?_, (himg u).symm⟩
      rw [mem_ball]
      have h1 : Real.tanh (dist (⟨discChart τ u, mapsTo_discChart τ hu⟩ : ℍ) τ / 2) ≤ 1 / 2 := by
        rw [← norm_discCoord, discCoord_discChart τ hu]
        linarith [hρ.2]
      have h2 := Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
        ⟨by norm_num, by norm_num⟩ |>.2 h1
      rw [Real.artanh_tanh] at h2
      linarith
    · nlinarith [mul_le_mul hρ'.le hρ'.le (by norm_num) hρ.1.le, mul_nonneg hK (sq_nonneg ρ)]

/-- The conjugate of a transformation by `v ↦ b + a v`, as a matrix. -/
def frameConjAux (a b : ℂ) (ha : a ≠ 0) (g : SL(2, ℂ)) : SL(2, ℂ) :=
  ⟨!![g 0 0 - b * g 1 0, (g 0 0 * b + g 0 1 - b * (g 1 0 * b + g 1 1)) / a;
      a * g 1 0, g 1 0 * b + g 1 1], by
    rw [Matrix.det_fin_two_of]
    field_simp
    linear_combination det_entries g⟩

theorem coe_frameConjAux {a b : ℂ} (ha : a ≠ 0) (g : SL(2, ℂ)) :
    (frameConjAux a b ha g : Matrix (Fin 2) (Fin 2) ℂ) =
      !![g 0 0 - b * g 1 0, (g 0 0 * b + g 0 1 - b * (g 1 0 * b + g 1 1)) / a;
        a * g 1 0, g 1 0 * b + g 1 1] :=
  rfl

/-- Conjugation of transformations by `v ↦ b + a v`. -/
def frameConj (a b : ℂ) (ha : a ≠ 0) : SL(2, ℂ) →* SL(2, ℂ) where
  toFun := frameConjAux a b ha
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_frameConjAux]
  map_mul' g g' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_frameConjAux, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> field_simp <;> ring

theorem coe_frameConj {a b : ℂ} (ha : a ≠ 0) (g : SL(2, ℂ)) :
    (frameConj a b ha g : Matrix (Fin 2) (Fin 2) ℂ) =
      !![g 0 0 - b * g 1 0, (g 0 0 * b + g 0 1 - b * (g 1 0 * b + g 1 1)) / a;
        a * g 1 0, g 1 0 * b + g 1 1] :=
  rfl

theorem injective_frameConj {a b : ℂ} (ha : a ≠ 0) : Injective (frameConj a b ha) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  have h : !![g 0 0 - b * g 1 0, (g 0 0 * b + g 0 1 - b * (g 1 0 * b + g 1 1)) / a;
      a * g 1 0, g 1 0 * b + g 1 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← coe_frameConj ha, hg, Matrix.SpecialLinearGroup.coe_one]
  have h10 : g 1 0 = 0 := by simpa [ha] using congr_fun₂ h 1 0
  have h00 : g 0 0 = 1 := by simpa [h10] using congr_fun₂ h 0 0
  have h11 : g 1 1 = 1 := by simpa [h10] using congr_fun₂ h 1 1
  have h01 : g 0 1 = 0 := by simpa [ha, h00, h10, h11] using congr_fun₂ h 0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

theorem frameConj_denom {a b : ℂ} (ha : a ≠ 0) (g : SL(2, ℂ)) (v : ℂ) :
    frameConj a b ha g 1 0 * v + frameConj a b ha g 1 1 = g 1 0 * (b + a * v) + g 1 1 := by
  simp [coe_frameConj]
  ring

/-- The conjugate acts in the frame as the transformation does in the plane. -/
theorem moebiusMap_frameConj {a b : ℂ} (ha : a ≠ 0) (g : SL(2, ℂ)) {v : ℂ}
    (hv : g 1 0 * (b + a * v) + g 1 1 ≠ 0) :
    moebiusMap (frameConj a b ha g) v = (moebiusMap g (b + a * v) - b) / a := by
  simp only [moebiusMap]
  rw [frameConj_denom ha g v, div_sub' hv, div_div, div_eq_div_iff hv (mul_ne_zero hv ha)]
  simp [coe_frameConj]
  field_simp
  ring

theorem moebiusDeriv_frameConj {a b : ℂ} (ha : a ≠ 0) (g : SL(2, ℂ)) (v : ℂ) :
    moebiusDeriv (frameConj a b ha g) v = moebiusDeriv g (b + a * v) := by
  rw [moebiusDeriv, moebiusDeriv, frameConj_denom]

/-- A transformation moving `k w` to `k w'` moves the disc coordinate of `w` to that of `w'` in
the frame. -/
theorem moebiusMap_frameConj_frameChart (ha : frameScale h τ ≠ 0) {g : SL(2, ℂ)} {w w' : ℍ}
    (hp : g 1 0 * k w + g 1 1 ≠ 0) (hg : moebiusMap g (k w) = k w') :
    moebiusMap (frameConj (frameScale h τ) (h τ) ha g) (frameChart h τ k σ (discCoord σ w)) =
      frameChart h τ k σ (discCoord σ w') := by
  rw [frameChart_discCoord, frameChart_discCoord, moebiusMap_frameConj ha g
    (by rwa [add_mul_toFrame ha]), add_mul_toFrame ha, hg, toFrame]

/-- **Invariance.** An invariant coefficient is invariant in the frame under the conjugate. -/
theorem frameCoefficient_eq_beltramiPullback (ha : frameScale h τ ≠ 0) {g : SL(2, ℂ)}
    (hg : μ =ᵐ[volume] beltramiPullback g μ) :
    frameCoefficient h τ φ μ =ᵐ[volume]
      beltramiPullback (frameConj (frameScale h τ) (h τ) ha g) (frameCoefficient h τ φ μ) := by
  have hqmp : Measure.QuasiMeasurePreserving (fun v => h τ + frameScale h τ * v) volume volume := by
    refine ((measurePreserving_add_left volume (h τ)).quasiMeasurePreserving).comp ⟨by fun_prop, ?_⟩
    rw [show HMul.hMul (frameScale h τ) = ⇑(LinearMap.mulLeft ℝ (frameScale h τ)) from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar]
    · exact Measure.smul_absolutelyContinuous
    · simpa [LinearMap.det_eq_zero_iff_ker_ne_bot] using
        LinearMap.ker_eq_bot.2 (mul_right_injective₀ ha)
  have hpole : ∀ᵐ v : ℂ, g 1 0 * (h τ + frameScale h τ * v) + g 1 1 ≠ 0 := by
    by_cases hc : g 1 0 = 0
    · refine .of_forall fun v h0 => ?_
      have hdet := det_entries g
      rw [hc, zero_mul, zero_add] at h0
      simp [hc, h0] at hdet
    · refine measure_mono_null (fun v hv => ?_)
        (measure_singleton ((-g 1 1 / g 1 0 - h τ) / frameScale h τ))
      rw [mem_singleton_iff, eq_div_iff ha, eq_sub_iff_add_eq, eq_div_iff hc]
      linear_combination not_not.1 hv
  filter_upwards [hqmp.ae hg, hpole] with v hv hv'
  simp only [beltramiPullback, frameCoefficient, moebiusDeriv_frameConj,
    moebiusMap_frameConj ha g hv']
  rw [mul_div_cancel₀ _ ha, add_sub_cancel, hv, beltramiPullback]
  ring

/-- Displacements in the half-plane read in the disc chart. -/
theorem norm_discShift_discCoord (τ w w' : ℍ) :
    ‖Port.discShift (discCoord τ w) (discCoord τ w')‖ = Real.tanh (dist w' w / 2) := by
  have hne : ∀ a b : ℍ, (a : ℂ) - conj (b : ℂ) ≠ 0 := fun a b h0 => by
    have := congr_arg Complex.im h0
    simp at this
    linarith [a.im_pos, b.im_pos]
  have hne' : conj (w : ℂ) - τ ≠ 0 := fun h0 => hne w τ (by
    simpa [sub_eq_zero, map_sub] using congr_arg conj h0)
  rw [UpperHalfPlane.tanh_half_dist, Complex.dist_eq, Complex.dist_eq,
    show Port.discShift (discCoord τ w) (discCoord τ w') = -((conj (w : ℂ) - τ) / ((w : ℂ) -
      conj (τ : ℂ))) * (((w' : ℂ) - w) / ((w' : ℂ) - conj (w : ℂ))) by
    rw [Port.discShift, div_eq_iff (Port.one_sub_conj_mul_ne_zero
      (mem_ball_zero_iff.1 (discCoord_mem_ball τ w))
      (mem_ball_zero_iff.1 (discCoord_mem_ball τ w'))), discCoord, discCoord, map_div₀, map_sub,
      map_sub, conj_conj]
    field_simp [hne w τ, hne w' τ, hne w' w]
    ring]
  rw [norm_mul, norm_neg, norm_div, norm_div,
    show ‖(w : ℂ) - conj (τ : ℂ)‖ = ‖conj (w : ℂ) - τ‖ by rw [← norm_conj, map_sub, conj_conj],
    div_self (norm_ne_zero_iff.2 hne'), one_mul]

end Kleinian.Gluing
