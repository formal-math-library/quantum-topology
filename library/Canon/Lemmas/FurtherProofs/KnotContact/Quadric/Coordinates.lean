/-
The complex coordinates of the symplectisation in which the structure of the quadric is standard.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Cylindrical
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The quadric as a complex manifold

The symplectisation of `ST*ℝ³` is the product of the affine quadric `w ⬝ w = 1` and the complex
plane.  For the structure of the quadric a map to it is holomorphic exactly if its coordinates are
holomorphic functions.

## Main definition

* `KnotContact.quadricCovector`: the point with given coordinates.

## Main results

* `KnotContact.existsUnique_quadric`: the coordinates determine the point and take all values.
* `KnotContact.isHolomorphicOn_quadricStructure_iff`: discs in the quadric.
-/

open Set
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace KnotContact

/-- The real part of a vector of `ℂ³`. -/
def realPart (w : Fin 3 → ℂ) : Space :=
  WithLp.toLp 2 fun i => (w i).re

/-- The imaginary part of a vector of `ℂ³`. -/
def imaginaryPart (w : Fin 3 → ℂ) : Space :=
  WithLp.toLp 2 fun i => (w i).im

/-- The covector with given coordinates in the quadric and in the complex plane. -/
def quadricCovector (y : (Fin 3 → ℂ) × ℂ) : Phase :=
  (y.2.im • ‖realPart y.1‖⁻¹ • realPart y.1 + imaginaryPart y.1,
    Real.exp (y.2.re + ‖realPart y.1‖) • ‖realPart y.1‖⁻¹ • realPart y.1)

theorem sum_sq_eq_one_iff (w : Fin 3 → ℂ) : ∑ i, w i ^ 2 = 1 ↔
    ‖realPart w‖ ^ 2 - ‖imaginaryPart w‖ ^ 2 = 1 ∧ ⟪realPart w, imaginaryPart w⟫ = 0 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Complex.ext_iff]
  simp only [Fin.sum_univ_three, PiLp.inner_apply, realPart, imaginaryPart, sq, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    RCLike.inner_apply, conj_trivial]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {x : Phase}

theorem realPart_quadricPoint (x : Phase) :
    realPart (quadricPoint x) = √(1 + ‖foot x‖ ^ 2) • direction x := by
  ext i
  simp [realPart, quadricPoint]

theorem imaginaryPart_quadricPoint (x : Phase) : imaginaryPart (quadricPoint x) = foot x := by
  ext i
  simp [imaginaryPart, quadricPoint]

theorem norm_realPart_quadricPoint (hx : x.2 ≠ 0) :
    ‖realPart (quadricPoint x)‖ = √(1 + ‖foot x‖ ^ 2) := by
  rw [realPart_quadricPoint, norm_smul, norm_direction hx, mul_one,
    Real.norm_of_nonneg (by positivity)]

theorem inner_direction_foot (hx : x.2 ≠ 0) : ⟪direction x, foot x⟫ = 0 := by
  simp [foot, inner_sub_right, inner_smul_right, norm_direction hx, level, real_inner_comm]

theorem sum_quadricPoint_sq (hx : x.2 ≠ 0) : ∑ i, quadricPoint x i ^ 2 = 1 := by
  rw [sum_sq_eq_one_iff, norm_realPart_quadricPoint hx, realPart_quadricPoint,
    imaginaryPart_quadricPoint, real_inner_smul_left, inner_direction_foot hx,
    Real.sq_sqrt (by positivity), add_sub_cancel_right, mul_zero]
  exact ⟨rfl, rfl⟩

theorem quadricCovector_quadricPoint (hx : x.2 ≠ 0) :
    quadricCovector (quadricPoint x, quadricHeight x) = x := by
  have h1 : √(1 + ‖foot x‖ ^ 2) ≠ 0 := by positivity
  rw [quadricCovector, norm_realPart_quadricPoint hx, realPart_quadricPoint,
    imaginaryPart_quadricPoint, inv_smul_smul₀ h1]
  simp [quadricHeight, Real.exp_log (norm_pos_iff.2 hx), norm_smul_direction hx, foot]

theorem quadricCovector_coordinates {w : Fin 3 → ℂ} (hw : ∑ i, w i ^ 2 = 1) (h : ℂ) :
    (quadricCovector (w, h)).2 ≠ 0 ∧ quadricPoint (quadricCovector (w, h)) = w ∧
      quadricHeight (quadricCovector (w, h)) = h := by
  obtain ⟨h1, h2⟩ := (sum_sq_eq_one_iff w).1 hw
  have h3 : 0 < ‖realPart w‖ := by
    by_contra! h3
    nlinarith [norm_nonneg (realPart w), sq_nonneg ‖imaginaryPart w‖]
  have h4 : ‖‖realPart w‖⁻¹ • realPart w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne']
  have h5 : ⟪imaginaryPart w, ‖realPart w‖⁻¹ • realPart w⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, h2, mul_zero]
  have hd : direction (quadricCovector (w, h)) = ‖realPart w‖⁻¹ • realPart w := by
    rw [direction, quadricCovector, norm_smul, h4, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      inv_smul_smul₀ (Real.exp_pos _).ne']
  have hh : level (quadricCovector (w, h)) = h.im := by
    rw [level, hd, quadricCovector, inner_add_left, h5, real_inner_smul_left,
      real_inner_self_eq_norm_sq, h4]
    simp
  have hf : foot (quadricCovector (w, h)) = imaginaryPart w := by
    rw [foot, hh, hd, quadricCovector, add_sub_cancel_left]
  have hr : √(1 + ‖imaginaryPart w‖ ^ 2) = ‖realPart w‖ := by
    rw [← h1, sub_add_cancel, Real.sqrt_sq h3.le]
  refine ⟨smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (h4 ▸ one_ne_zero)),
    funext fun i => ?_, ?_⟩
  · rw [quadricPoint, hf, hd, hr, PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h3.ne']
    exact Complex.re_add_im (w i)
  · rw [quadricHeight, hf, hh, hr, quadricCovector, norm_smul, h4, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, add_sub_cancel_right]
    exact Complex.re_add_im h

/-- The coordinates determine the point and take all values. -/
theorem existsUnique_quadric {w : Fin 3 → ℂ} (hw : ∑ i, w i ^ 2 = 1) (h : ℂ) :
    ∃! x : Phase, x.2 ≠ 0 ∧ quadricPoint x = w ∧ quadricHeight x = h :=
  ⟨_, quadricCovector_coordinates hw h, fun x ⟨hx, h1, h2⟩ => by
    rw [← h1, ← h2, quadricCovector_quadricPoint hx]⟩

theorem contDiffOn_quadricCoordinates :
    ContDiffOn ℝ ∞ (fun x => (quadricPoint x, quadricHeight x)) {x | x.2 ≠ 0} := by
  have h {f : Phase → ℝ} (hf : ContDiffOn ℝ ∞ f {x | x.2 ≠ 0}) :
      ContDiffOn ℝ ∞ (fun x => (f x : ℂ)) {x | x.2 ≠ 0} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  refine (contDiffOn_pi.2 fun i => ?_).prodMk ?_
  · exact (h (contDiffOn_sqrt_foot.mul (contDiffOn_euclidean.1 contDiffOn_direction i))).add
      ((h (contDiffOn_euclidean.1 contDiffOn_foot i)).mul contDiffOn_const)
  · exact (h ((contDiffOn_norm_snd.log fun x hx => norm_ne_zero_iff.2 hx).sub
      contDiffOn_sqrt_foot)).add ((h contDiffOn_level).mul contDiffOn_const)

theorem hasFDerivAt_quadric (hx : x.2 ≠ 0) :
    HasFDerivAt (fun x => (quadricPoint x, quadricHeight x))
      (fderiv ℝ (fun x => (quadricPoint x, quadricHeight x)) x) x :=
  ((contDiffOn_quadricCoordinates.contDiffAt
    ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt

section Curve

variable {γ : ℝ → Phase} {t σ τ : ℝ} {v w : Space}

theorem hasDerivAt_snd (h : HasDerivAt γ (frameVector (γ t) σ τ v w) t) :
    HasDerivAt (fun s => (γ s).2) (‖(γ t).2‖ • (τ • direction (γ t) + w)) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h

theorem hasDerivAt_norm_snd (h : HasDerivAt γ (frameVector (γ t) σ τ v w) t) (h0 : (γ t).2 ≠ 0)
    (hw : ⟪direction (γ t), w⟫ = 0) : HasDerivAt (fun s => ‖(γ s).2‖) (‖(γ t).2‖ * τ) t := by
  have h1 := norm_ne_zero_iff.2 h0
  have h2 := (hasDerivAt_snd h).norm_sq.sqrt (pow_ne_zero 2 h1)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr_deriv ?_
  nth_rw 1 [← norm_smul_direction h0]
  simp [inner_smul_left, inner_smul_right, inner_add_right, hw, norm_direction h0]
  field_simp

theorem hasDerivAt_direction (h : HasDerivAt γ (frameVector (γ t) σ τ v w) t) (h0 : (γ t).2 ≠ 0)
    (hw : ⟪direction (γ t), w⟫ = 0) : HasDerivAt (fun s => direction (γ s)) w t := by
  have h1 := norm_ne_zero_iff.2 h0
  refine (((hasDerivAt_norm_snd h h0 hw).inv h1).smul (hasDerivAt_snd h)).congr_deriv ?_
  rw [Pi.inv_apply, inv_smul_smul₀ h1, direction]
  match_scalars <;> field_simp
  ring

theorem hasDerivAt_level (h : HasDerivAt γ (frameVector (γ t) σ τ v w) t) (h0 : (γ t).2 ≠ 0)
    (hv : ⟪direction (γ t), v⟫ = 0) (hw : ⟪direction (γ t), w⟫ = 0) :
    HasDerivAt (fun s => level (γ s)) (σ + ⟪foot (γ t), w⟫) t := by
  refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h).inner ℝ
    (hasDerivAt_direction h h0 hw)).congr_deriv ?_
  simp [frameVector, inner_add_left, inner_smul_left, norm_direction h0, real_inner_comm _ v, hv,
    foot, inner_sub_left, hw, add_comm]

theorem hasDerivAt_foot (h : HasDerivAt γ (frameVector (γ t) σ τ v w) t) (h0 : (γ t).2 ≠ 0)
    (hv : ⟪direction (γ t), v⟫ = 0) (hw : ⟪direction (γ t), w⟫ = 0) :
    HasDerivAt (fun s => foot (γ s))
      (v - level (γ t) • w - ⟪foot (γ t), w⟫ • direction (γ t)) t := by
  refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h).sub
    ((hasDerivAt_level h h0 hv hw).smul (hasDerivAt_direction h h0 hw))).congr_deriv ?_
  simp only [frameVector, ContinuousLinearMap.coe_fst']
  module

theorem hasDerivAt_sqrt_foot (h : HasDerivAt γ (frameVector (γ t) σ τ v w) t) (h0 : (γ t).2 ≠ 0)
    (hv : ⟪direction (γ t), v⟫ = 0) (hw : ⟪direction (γ t), w⟫ = 0) :
    HasDerivAt (fun s => √(1 + ‖foot (γ s)‖ ^ 2))
      (⟪foot (γ t), v - level (γ t) • w⟫ / √(1 + ‖foot (γ t)‖ ^ 2)) t := by
  refine (((hasDerivAt_foot h h0 hv hw).norm_sq.const_add 1).sqrt (by positivity)).congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (direction (γ t)),
    inner_direction_foot h0, mul_zero, sub_zero, mul_div_mul_left _ _ two_ne_zero]

/-- The derivative of the coordinates along a curve. -/
theorem hasDerivAt_quadric (h : HasDerivAt γ (frameVector (γ t) σ τ v w) t) (h0 : (γ t).2 ≠ 0)
    (hv : ⟪direction (γ t), v⟫ = 0) (hw : ⟪direction (γ t), w⟫ = 0) :
    HasDerivAt (fun s => (quadricPoint (γ s), quadricHeight (γ s)))
      (fun i => (⟪foot (γ t), v - level (γ t) • w⟫ / √(1 + ‖foot (γ t)‖ ^ 2) * direction (γ t) i +
          √(1 + ‖foot (γ t)‖ ^ 2) * w i : ℝ) +
        ((v - level (γ t) • w - ⟪foot (γ t), w⟫ • direction (γ t)) i : ℝ) * Complex.I,
      (τ - ⟪foot (γ t), v - level (γ t) • w⟫ / √(1 + ‖foot (γ t)‖ ^ 2) : ℝ) +
        (σ + ⟪foot (γ t), w⟫ : ℝ) * Complex.I) t := by
  have hi {f : ℝ → Space} {f' : Space} (hf : HasDerivAt f f' t) (i : Fin 3) :
      HasDerivAt (fun s => f s i) (f' i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
  have hc := hasDerivAt_sqrt_foot h h0 hv hw
  refine (hasDerivAt_pi.2 fun i => ?_).prodMk ?_
  · exact (hc.mul (hi (hasDerivAt_direction h h0 hw) i)).ofReal_comp.add
      ((hi (hasDerivAt_foot h h0 hv hw) i).ofReal_comp.mul_const _)
  · have hn := (hasDerivAt_norm_snd h h0 hw).log (norm_ne_zero_iff.2 h0)
    rw [mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 h0)] at hn
    exact (hn.sub hc).ofReal_comp.add ((hasDerivAt_level h h0 hv hw).ofReal_comp.mul_const _)

end Curve

/-- The derivative of the coordinates. -/
theorem fderiv_quadric_frameVector (hx : x.2 ≠ 0) (σ τ : ℝ) {v w : Space}
    (hv : ⟪direction x, v⟫ = 0) (hw : ⟪direction x, w⟫ = 0) :
    fderiv ℝ (fun x => (quadricPoint x, quadricHeight x)) x (frameVector x σ τ v w) =
      (fun i => (⟪foot x, v - level x • w⟫ / √(1 + ‖foot x‖ ^ 2) * direction x i +
          √(1 + ‖foot x‖ ^ 2) * w i : ℝ) +
        ((v - level x • w - ⟪foot x, w⟫ • direction x) i : ℝ) * Complex.I,
      (τ - ⟪foot x, v - level x • w⟫ / √(1 + ‖foot x‖ ^ 2) : ℝ) +
        (σ + ⟪foot x, w⟫ : ℝ) * Complex.I) := by
  have h0 : x + (0 : ℝ) • frameVector x σ τ v w = x := by simp
  have hγ : HasDerivAt (fun s : ℝ => x + s • frameVector x σ τ v w) (frameVector x σ τ v w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (frameVector x σ τ v w)).const_add x
  have h1 := hasDerivAt_quadric (γ := fun s : ℝ => x + s • frameVector x σ τ v w) (t := 0)
    (σ := σ) (τ := τ) (v := v) (w := w)
  simp only [h0] at h1
  exact ((hasFDerivAt_quadric hx).comp_hasDerivAt_of_eq 0 hγ h0.symm).unique (h1 hγ hx hv hw)

/-- The coordinates respect the structures. -/
theorem fderiv_quadric_quadricStructure {κ : Space → ℝ} (hx : x.2 ≠ 0) (h : κ x.1 = 1) (X : Phase) :
    fderiv ℝ (fun x => (quadricPoint x, quadricHeight x)) x (quadricStructure κ x X) =
      Complex.I • fderiv ℝ (fun x => (quadricPoint x, quadricHeight x)) x X := by
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  have hc : 0 < √(1 + ‖foot x‖ ^ 2) := by positivity
  have e : quadricStructure κ x (frameVector x σ τ v w) = frameVector x τ (-σ)
      (√(1 + ‖foot x‖ ^ 2) • w - (level x / √(1 + ‖foot x‖ ^ 2)) • (v - level x • w))
      (-((√(1 + ‖foot x‖ ^ 2))⁻¹ • (v - level x • w))) := by
    rw [quadricStructure, planarStructure_frameVector hx _ _ hv hw, h]
    congr 1
    · match_scalars <;> field_simp
      ring
    · have h1 : √(1 + ‖foot x‖ ^ 2) ^ 2 + level x ^ 2 ≠ 0 := by positivity
      match_scalars <;> field_simp
      ring
  rw [e, fderiv_quadric_frameVector hx _ _ hv hw, fderiv_quadric_frameVector hx]
  · generalize √(1 + ‖foot x‖ ^ 2) = c at *
    refine Prod.ext (funext fun i => Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [inner_add_right, inner_sub_right, inner_smul_right] <;> field_simp <;> ring
  · simp [inner_sub_right, inner_smul_right, hv, hw]
  · simp [inner_sub_right, inner_smul_right, hv, hw]

theorem contDiffAt_quadricCovector {y : (Fin 3 → ℂ) × ℂ} (hy : realPart y.1 ≠ 0) :
    ContDiffAt ℝ ∞ quadricCovector y := by
  have hr : ContDiff ℝ ∞ fun y : (Fin 3 → ℂ) × ℂ => realPart y.1 := contDiff_euclidean.2 fun i =>
    Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ i).comp contDiff_fst)
  have hi : ContDiff ℝ ∞ fun y : (Fin 3 → ℂ) × ℂ => imaginaryPart y.1 := contDiff_euclidean.2
    fun i => Complex.imCLM.contDiff.comp ((contDiff_apply ℝ ℂ i).comp contDiff_fst)
  have hn := hr.contDiffAt (x := y).norm ℝ hy
  have he := (hn.inv (norm_ne_zero_iff.2 hy)).smul hr.contDiffAt
  exact (((Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt.smul he).add hi.contDiffAt).prodMk
    ((((Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt.add hn).exp).smul he)

theorem realPart_quadricPoint_ne_zero (hx : x.2 ≠ 0) : realPart (quadricPoint x) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_realPart_quadricPoint hx]
  positivity

theorem injective_fderiv_quadric (hx : x.2 ≠ 0) :
    Function.Injective (fderiv ℝ (fun x => (quadricPoint x, quadricHeight x)) x) := by
  have h1 := (((contDiffAt_quadricCovector (y := (quadricPoint x, quadricHeight x))
    (realPart_quadricPoint_ne_zero hx)).differentiableAt (by simp)).hasFDerivAt).comp x
      (hasFDerivAt_quadric hx)
  have h2 : id =ᶠ[𝓝 x] quadricCovector ∘ fun x => (quadricPoint x, quadricHeight x) :=
    Filter.mem_of_superset ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hx)
      fun y hy => (quadricCovector_quadricPoint hy).symm
  exact Function.LeftInverse.injective
    (DFunLike.congr_fun ((h1.congr_of_eventuallyEq h2).unique (hasFDerivAt_id x)))

theorem quadricStructure_apply_apply {κ : Space → ℝ} (hx : x.2 ≠ 0) (h : κ x.1 = 1) (v : Phase) :
    quadricStructure κ x (quadricStructure κ x v) = -v := by
  have h1 : quadricStructure κ x = quadricStructure (fun _ => 1) x := by
    simp only [quadricStructure, planarStructure, h]
  rw [h1]
  exact (isCylindrical_quadricStructure contDiff_const fun _ => right_mem_Icc.2
    zero_le_one).apply_apply x hx v

/-- **Discs in the quadric** are those whose coordinates are holomorphic functions. -/
theorem isHolomorphicOn_quadricStructure_iff {κ : Space → ℝ} {u : ℂ → Phase} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (h0 : ∀ z ∈ Ω, (u z).2 ≠ 0) (h1 : ∀ z ∈ Ω, κ (u z).1 = 1) :
    HolomorphicCurve.IsHolomorphicOn (quadricStructure κ) u Ω ↔
      (∀ i, DifferentiableOn ℂ (fun z => quadricPoint (u z) i) Ω) ∧
        DifferentiableOn ℂ (fun z => quadricHeight (u z)) Ω := by
  have hp : ((∀ i, DifferentiableOn ℂ (fun z => quadricPoint (u z) i) Ω) ∧
      DifferentiableOn ℂ (fun z => quadricHeight (u z)) Ω) ↔
      DifferentiableOn ℂ (fun z => (quadricPoint (u z), quadricHeight (u z))) Ω :=
    ⟨fun h => (differentiableOn_pi.2 h.1).prodMk h.2, fun h => ⟨differentiableOn_pi.1 h.fst, h.snd⟩⟩
  rw [hp]
  refine ⟨fun h z hz => ?_, fun h => ?_⟩
  · have hu := ((h.1.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hd := (hasFDerivAt_quadric (h0 z hz)).comp z hu
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd.differentiableAt, ?_⟩).differentiableWithinAt
    have h2 := h.fderiv_mul_I hz (quadricStructure_apply_apply (h0 z hz) (h1 z hz)) 1
    rw [mul_one] at h2
    change fderiv ℝ ((fun x => (quadricPoint x, quadricHeight x)) ∘ u) z _ =
      _ • fderiv ℝ ((fun x => (quadricPoint x, quadricHeight x)) ∘ u) z _
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2,
      fderiv_quadric_quadricStructure (h0 z hz) (h1 z hz)]
  · have hu : ContDiffOn ℝ ∞ u Ω := fun z hz => by
      have h2 := (contDiffAt_quadricCovector (y := (quadricPoint (u z), quadricHeight (u z)))
        (realPart_quadricPoint_ne_zero (h0 z hz))).comp z
          (((h.contDiffOn hΩ).contDiffAt (hΩ.mem_nhds hz)).restrict_scalars ℝ)
      exact (h2.congr_of_eventuallyEq (Filter.mem_of_superset (hΩ.mem_nhds hz)
        fun y hy => (quadricCovector_quadricPoint (h0 y hy)).symm)).contDiffWithinAt
    refine ⟨hu, fun z hz => ?_⟩
    have hd := (hasFDerivAt_quadric (h0 z hz)).comp z
      ((hu.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (differentiableAt_complex_iff_differentiableAt_real.1
      (h.differentiableAt (hΩ.mem_nhds hz))).2
    change fderiv ℝ ((fun x => (quadricPoint x, quadricHeight x)) ∘ u) z _ =
      _ • fderiv ℝ ((fun x => (quadricPoint x, quadricHeight x)) ∘ u) z _ at h2
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h2
    refine (map_eq_zero_iff _ (injective_fderiv_quadric (h0 z hz))).1 ?_
    rw [map_add, fderiv_quadric_quadricStructure (h0 z hz) (h1 z hz), h2, smul_smul,
      Complex.I_mul_I, neg_one_smul, add_neg_cancel]

end KnotContact

end
