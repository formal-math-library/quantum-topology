/-
Gauge transformations of pairs of a one-form and a spinor, and the perturbed gradient.
-/
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.GaugeEquivariance
import Canon.Lemmas.SeibergWitten.GaugeGroup.Equivariance
import Canon.Lemmas.SeibergWitten.GaugeRotationField

/-!
# Gauge equivariance of the perturbed gradient

The gradient of a gauge invariant functional commutes with gauge transformations: the one-form is
unchanged and the spinor is multiplied.  So does the gradient of the Chern-Simons-Dirac functional,
hence also that of the perturbed functional for a tame perturbation.

## Main definitions

* `FurtherProofs.MonopoleKnot.turnField he u g h`: the action on variations.
* `FurtherProofs.MonopoleKnot.orbitDirection he u x f`: the infinitesimal action on pairs.

## Main results

* `FurtherProofs.MonopoleKnot.apply_gaugeField_of_isTame`: tame perturbations are equivariant.
* `FurtherProofs.MonopoleKnot.gradient_gaugeField`: the perturbed gradient is equivariant.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

section Group

variable {g h : Y → ℂ}

/-- The inverse of a function of modulus one is its conjugate. -/
theorem inv_eq_conj (hg : g ∈ gaugeGroup Y) (y : Y) : (g y)⁻¹ = conj (g y) :=
  inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 y]; norm_num)

/-- The inverse of a gauge transformation. -/
theorem inv_mem_gaugeGroup (hg : g ∈ gaugeGroup Y) : (fun y => (g y)⁻¹) ∈ gaugeGroup Y :=
  ⟨((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1).congr fun y => inv_eq_conj hg y,
    fun y => by rw [norm_inv, hg.2 y, inv_one]⟩

/-- The product of two gauge transformations. -/
theorem mul_mem_gaugeGroup (hg : g ∈ gaugeGroup Y) (hh : h ∈ gaugeGroup Y) :
    (fun y => g y * h y) ∈ gaugeGroup Y :=
  ⟨contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hg.1 hh.1,
    fun y => by rw [norm_mul, hg.2 y, hh.2 y, mul_one]⟩

/-- A constant of modulus one is a gauge transformation. -/
theorem const_mem_gaugeGroup {z : ℂ} (hz : ‖z‖ = 1) : (fun _ => z) ∈ gaugeGroup Y :=
  ⟨contMDiff_const, fun _ => hz⟩

end Group

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The action of a gauge transformation on a variation `(b, Ψ)`: the spinor is multiplied. -/
def turnField (g : Y → ℂ) (h : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  (h.1, fun y => spinorSMul (direction he u y) (g y) (h.2 y))

/-- The infinitesimal action at the pair `x = (a, Φ)` of the function `i f`: `(-2 df, i f Φ)`. -/
def orbitDirection (x : MonopoleFloer.Field Y) (f : Y → ℝ) : MonopoleFloer.Field Y :=
  (fun y k => -2 * frameDeriv e k f y,
    fun y => f y • spinorSMul (direction he u y) Complex.I (x.2 y))

variable {he u} {g : Y → ℂ}

section Smooth

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hn in
/-- The product of a smooth spinor with a smooth function, for a smooth complex structure. -/
theorem contMDiff_spinorSMul (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) {ψ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => spinorSMul (direction he u y) (g y) (ψ y) := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).re := Complex.reCLM.contMDiff.comp hg
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).im := Complex.imCLM.contMDiff.comp hg
  refine ((hre.smul hψ).sub (him.smul (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hψ
    (imQCLM.contMDiff.comp hn)))).congr fun y => ?_
  simp [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, imQCLM_apply]

include hn in
/-- Gauge transformations act on smooth variations. -/
theorem isSmoothField_turnField (hg : g ∈ gaugeGroup Y) {h : MonopoleFloer.Field Y}
    (hh : IsSmoothField h) : IsSmoothField (turnField he u g h) :=
  ⟨hh.1, contMDiff_spinorSMul hn hg.1 hh.2⟩

include hn in
/-- Gauge transformations act on smooth pairs. -/
theorem isSmoothField_gaugeField (hg : g ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : IsSmoothField (gaugeField he u g x) := by
  refine ⟨contMDiff_pi_space.2 fun k => ?_, contMDiff_spinorSMul hn hg.1 hx.2⟩
  refine ((contMDiff_pi_space.1 hx.1 k).add (((-2 : ℝ) • Complex.imCLM).contMDiff.comp
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) (inv_mem_gaugeGroup hg).1
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1)))).congr
        fun y => ?_
  simp only [gaugeField, Pi.add_apply, Function.comp_apply]
  simp
  ring

end Smooth

section Algebra

/-- Complex multiplication by a number of modulus one preserves the scalar product. -/
theorem inner_spinorSMul {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : ‖z‖ = 1) (ψ φ : ℍ[ℝ]) : ⟪spinorSMul n z ψ, spinorSMul n z φ⟫ = ⟪ψ, φ⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← spinorSMul_add, norm_spinorSMul hn hz]

/-- A gauge transformation and its inverse cancel on variations. -/
theorem turnField_inv (hu : ∀ y, u y ≠ 0) (hg : g ∈ gaugeGroup Y) (h : MonopoleFloer.Field Y) :
    turnField he u g (turnField he u (fun y => (g y)⁻¹) h) = h := by
  refine Prod.ext rfl (funext fun y => ?_)
  have hy : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
  simp only [turnField, spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu y)),
    inv_mul_cancel₀ hy]
  simp [spinorSMul]

/-- The gauge transform of a moved pair is the transform moved by the turned variation. -/
theorem gaugeField_add_smul (x h : MonopoleFloer.Field Y) (s : ℝ) :
    gaugeField he u g (x + s • h) = gaugeField he u g x + s • turnField he u g h := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp only [gaugeField, turnField, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    ring
  · simp only [gaugeField, turnField, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      spinorSMul_add, spinorSMul_smul]

end Algebra

/-- The derivatives of the spinor of a gauge transform. -/
theorem frameDeriv_gaugeField_snd (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : g ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (y : Y)
    (i : Fin 3) :
    frameDeriv e i (gaugeField he u g x).2 y =
      spinorSMul (direction he u y)
          (-Complex.I * (-(conj (g y) * frameDeriv e i g y).im : ℝ) * g y) (x.2 y) +
        (spinorSMul (direction he u y) (g y) (frameDeriv e i x.2 y) -
          (g y).im • (x.2 y * frameDeriv e i (fun z => imQ (direction he u z)) y)) := by
  have hN : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => imQ (direction he u z)) y :=
    imQCLM.mdifferentiableAt.comp y (hn.mdifferentiableAt (by simp))
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) g y := hg.1.mdifferentiableAt (by simp)
  have hz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
      (fun z => ((g z).re : ℍ[ℝ]) - (g z).im • imQ (direction he u z)) y := by
    have hre : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => (g z).re) y :=
      Complex.reCLM.mdifferentiableAt.comp y hd
    have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => (g z).im) y :=
      Complex.imCLM.mdifferentiableAt.comp y hd
    have h : (fun z => ((g z).re : ℍ[ℝ]) - (g z).im • imQ (direction he u z)) =
        fun z => (g z).re • (1 : ℍ[ℝ]) - (g z).im • imQ (direction he u z) := funext fun z => by
      rw [← Quaternion.coe_mul_eq_smul (g z).re, mul_one]
    rw [h]
    exact (hre.smul mdifferentiableAt_const).sub (him.smul hN)
  have h1 := frameDeriv_fun_mul e i (hx.2.mdifferentiableAt (x := y) (by simp)) hz
  rw [frameDeriv_re_sub_im_smul hd hN] at h1
  have h2 := frameDeriv_eq_I_mul_im_mul (e := e) hg.1 hg.2 i y
  refine h1.trans ?_
  have h3 : -Complex.I * (-(conj (g y) * frameDeriv e i g y).im : ℝ) * g y =
      frameDeriv e i g y := by
    conv_rhs => rw [h2]
    push_cast
    ring
  rw [h3]
  simp only [spinorSMul, mul_sub, mul_smul_comm]
  abel

/-- **The perturbed gradient is gauge equivariant** where the perturbation is. -/
theorem gradient_gaugeField_of_equivariant (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hg : g ∈ gaugeGroup Y)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hq : q (gaugeField he u g x) = turnField he u g (q x)) :
    gradient he u q (gaugeField he u g x) = turnField he u g (gradient he u q x) := by
  set θ : Fin 3 → Y → ℝ := fun k z => -(conj (g z) * frameDeriv e k g z).im with hθ
  have hform : ∀ z k, (gaugeField he u g x).1 z k = x.1 z k + 2 * θ k z := fun z k => by
    simp only [gaugeField, inv_eq_conj hg, hθ]
    ring
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have hd : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
        (fun z => (conj (g z) * frameDeriv e j g z).im) y := fun j =>
      Complex.imCLM.mdifferentiableAt.comp y
        ((contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1)
          (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j)
            hg.1)).mdifferentiableAt (by simp))
    have hdθ : ∀ i j, frameDeriv e i (θ j) y =
        -frameDeriv e i (fun z => (conj (g z) * frameDeriv e j g z).im) y := fun i j =>
      frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℝ) (hd j)
    have hθc : ∀ i j, frameDeriv e i (θ j) y - frameDeriv e j (θ i) y =
        ∑ k, structureFunction he i j k y * θ k y := fun i j => by
      have h := frameDeriv_im_conj_mul_frameDeriv_sub he hg.1 hg.2 i j y
      rw [hdθ, hdθ]
      simp only [hθ, mul_neg, Finset.sum_neg_distrib, ← h]
      ring
    have hda : (fun i j => frameDeriv e i (fun z => (gaugeField he u g x).1 z j) y) =
        fun i => (fun j => frameDeriv e i (fun z => x.1 z j) y) +
          (2 : ℝ) • fun j => frameDeriv e i (θ j) y := by
      funext i j
      have hθd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (θ j) y :=
        (-ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt.comp y (hd j)
      have h1 := frameDeriv_fun_add e i (f := fun z => x.1 z j) (g := fun z => 2 * θ j z) (x := y)
        ((contMDiff_pi_space.1 hx.1 j).mdifferentiableAt (by simp))
        (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt.comp y hθd)
      have h2 : frameDeriv e i (fun z => 2 * θ j z) y = 2 * frameDeriv e i (θ j) y :=
        frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) hθd
      simp only [hform, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hz : (g y).re ^ 2 + (g y).im ^ 2 = 1 := by
      have h := Complex.sq_norm (g y)
      rw [hg.2 y, Complex.normSq_apply] at h
      linear_combination -h
    have ha : (gaugeField he u g x).1 y = x.1 y + (2 : ℝ) • fun k => θ k y :=
      funext fun k => hform y k
    have hψ : (gaugeField he u g x).2 y = spinorSMul (direction he u y) (g y) (x.2 y) := rfl
    simp only [gradient, starCurvature, hq, turnField, hda, ha, hψ,
      curvature_add_two_smul he u y hθc,
      quadratic_spinorSMul_unit (direction_sq_add_sq_add_sq he u (hu y)) hz]
  · have hd : (fun i => frameDeriv e i (gaugeField he u g x).2 y) = _ :=
      funext fun i => frameDeriv_gaugeField_snd hn hg hx y i
    have key := dirac_gaugeJet he u hu y (g y) (fun k => θ k y) (x.2 y) (x.1 y)
      fun i => frameDeriv e i x.2 y
    have ha : (gaugeField he u g x).1 y = x.1 y + (2 : ℝ) • fun k => θ k y :=
      funext fun k => hform y k
    have hψ : (gaugeField he u g x).2 y = spinorSMul (direction he u y) (g y) (x.2 y) := rfl
    simp only [gradient, diracOperator, hq, turnField, hd, ha, hψ, spinorSMul_add]
    rw [show dirac he u y _ _ _ = _ from key]
    congr 1
    simp [spinorSMul]

/-- The integrand of the scalar product of smooth fields is continuous. -/
theorem continuous_fieldInner {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {x h : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) :
    Continuous fun p => ⟪x.2 p, h.2 p⟫ + (1 / 4) * ∑ k, x.1 p k * h.1 p k :=
  (hx.2.continuous.inner hh.2.continuous).add (continuous_const.mul (continuous_finsetSum _
    fun k _ => ((continuous_apply k).comp hx.1.continuous).mul
      ((continuous_apply k).comp hh.1.continuous)))

/-- A smooth pair moved by a multiple of a smooth variation is smooth. -/
theorem isSmoothField_add_smul {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {x h : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) (s : ℝ) : IsSmoothField (x + s • h) :=
  ⟨hx.1.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hh.1),
    hx.2.add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hh.2)⟩

/-- Gauge transformations preserve the scalar product. -/
theorem fieldInner_turnField [MeasurableSpace Y] [BorelSpace Y] (hu : ∀ y, u y ≠ 0)
    (hg : g ∈ gaugeGroup Y) (x h : MonopoleFloer.Field Y) :
    fieldInner e (turnField he u g x) (turnField he u g h) = fieldInner e x h := by
  simp only [fieldInner, turnField, inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu _))
    (hg.2 _)]

/-- A map of smooth families takes smooth fields to smooth fields. -/
theorem isSmoothField_apply {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : ∀ (n : ℕ) (z : (Fin n → ℝ) → MonopoleFloer.Field Y), IsSmoothFamily z →
      IsSmoothFamily fun p => q (z p)) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    IsSmoothField (q x) := by
  have h := hq 0 (fun _ => x) ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩
  have hi : ContMDiff (𝓡 3) (𝓘(ℝ, Fin 0 → ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : Fin 0 → ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨h.1.comp hi, h.2.comp hi⟩

section Tame

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

variable (he)

include he in
/-- The scalar product is additive in the first field. -/
theorem fieldInner_add_left {x x' h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') (hh : IsSmoothField h) :
    fieldInner e (x + x') h = fieldInner e x h + fieldInner e x' h := by
  rw [fieldInner, fieldInner, fieldInner,
    ← integral_add (integrable_frameVolume he (continuous_fieldInner hx hh))
      (integrable_frameVolume he (continuous_fieldInner hx' hh))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, inner_add_left, add_mul,
    Finset.sum_add_distrib]
  ring

include he in
/-- The scalar product is subtractive in the first field. -/
theorem fieldInner_sub_left {x x' h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') (hh : IsSmoothField h) :
    fieldInner e (x - x') h = fieldInner e x h - fieldInner e x' h := by
  rw [fieldInner, fieldInner, fieldInner,
    ← integral_sub (integrable_frameVolume he (continuous_fieldInner hx hh))
      (integrable_frameVolume he (continuous_fieldInner hx' hh))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, inner_sub_left, sub_mul,
    Finset.sum_sub_distrib]
  ring

include he in
/-- A smooth field of norm zero is zero. -/
theorem eq_zero_of_fieldInner_self {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h : fieldInner e x x = 0) : x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have hc := continuous_fieldInner hx hx
  have h1 : ∀ p, 0 ≤ ∑ k, x.1 p k * x.1 p k := fun p =>
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h0 : ∀ p, 0 ≤ ⟪x.2 p, x.2 p⟫ + (1 / 4) * ∑ k, x.1 p k * x.1 p k := fun p =>
    add_nonneg real_inner_self_nonneg (mul_nonneg (by norm_num) (h1 p))
  have h2 := (hc.ae_eq_iff_eq (frameVolume e) (continuous_const (y := (0 : ℝ)))).1
    ((integral_eq_zero_iff_of_nonneg h0 (integrable_frameVolume he hc)).1 h)
  have h3 : ∀ p, x.2 p = 0 ∧ ∑ k, x.1 p k * x.1 p k = 0 := fun p => by
    have h3 : ⟪x.2 p, x.2 p⟫ + (1 / 4) * ∑ k, x.1 p k * x.1 p k = 0 := congrFun h2 p
    have h4 := h1 p
    have h5 : 0 ≤ ⟪x.2 p, x.2 p⟫ := real_inner_self_nonneg
    exact ⟨inner_self_eq_zero (𝕜 := ℝ).1 (by linarith), by linarith⟩
  exact Prod.ext (funext fun p => funext fun k => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 (h3 p).2 k
      (Finset.mem_univ k))) (funext fun p => (h3 p).1)

variable {he} [T2Space Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Tame perturbations are gauge equivariant.** -/
theorem apply_gaugeField_of_isTame (hq : IsTame he u q) (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hg : g ∈ gaugeGroup Y)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    q (gaugeField he u g x) = turnField he u g (q x) := by
  obtain ⟨f, hf, hfq⟩ := hq.exists_gradient
  have hgx := isSmoothField_gaugeField hn hg hx
  have h1 := isSmoothField_apply hq.smooth hgx
  have h2 := isSmoothField_turnField hn hg (isSmoothField_apply hq.smooth hx)
  have key : ∀ h, IsSmoothField h →
      fieldInner e (q (gaugeField he u g x)) h = fieldInner e (turnField he u g (q x)) h := by
    intro h hh
    have hi := isSmoothField_turnField hn (inv_mem_gaugeGroup hg) hh
    have h3 := hfq _ _ hgx hh
    rw [← turnField_inv hu hg h] at h3 ⊢
    rw [fieldInner_turnField hu hg]
    refine h3.unique ((hfq _ _ hx hi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_))
    simp only [← gaugeField_add_smul]
    exact hf g hg _ (isSmoothField_add_smul hx hi s)
  have h3 : IsSmoothField (q (gaugeField he u g x) - turnField he u g (q x)) :=
    ⟨h1.1.sub h2.1, h1.2.sub h2.2⟩
  refine sub_eq_zero.1 (eq_zero_of_fieldInner_self he h3 ?_)
  rw [fieldInner_sub_left he h1 h2 h3, key _ h3, sub_self]

/-- **The perturbed gradient is gauge equivariant** for a tame perturbation. -/
theorem gradient_gaugeField (hq : IsTame he u q) (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hg : g ∈ gaugeGroup Y)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    gradient he u q (gaugeField he u g x) = turnField he u g (gradient he u q x) :=
  gradient_gaugeField_of_equivariant hu hn hg hx (apply_gaugeField_of_isTame hq hu hn hg hx)

end Tame

end FurtherProofs.MonopoleKnot
