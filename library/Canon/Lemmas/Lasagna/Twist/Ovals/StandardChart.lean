/-
A chart of the sphere in which the two great circles are two linked circles.
-/
import Canon.Lemmas.Lasagna.Twist.Saddle.Cone
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface

/-!
# The standard chart of the Hopf link

An inverse stereographic projection, composed with a similarity, carries the circle of radius `1`
about `1` in the picture plane and the circle of radius `3 / 4` about `-1 / 4` in the plane of
the real axis and the height onto the great circles of the first and of the last two
coordinates.  The directions normal to the planes of the two circles go to constant vectors.

## Main definitions and results

* `Lasagna.Winding.standardChart`: the chart.
* `Lasagna.Winding.standardChart_image_firstCircle`, `standardChart_image_secondCircle`: the
  images of the two circles.
* `Lasagna.Winding.chartDiff_standardChart_first`, `chartDiff_standardChart_second`: the normal
  directions.
-/

open scoped Manifold ContDiff
open Set Function Metric Module
open Lasagna.LevelSheet (Slice)
open Lasagna.Saddle

noncomputable section

namespace Lasagna.Winding

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The square of the distance from the origin of the slice. -/
def sliceSq (p : Slice) : ℝ := p.1.re ^ 2 + p.1.im ^ 2 + p.2 ^ 2

/-- The denominator of the chart. -/
def standardDenom (p : Slice) : ℝ := 5 * sliceSq p - 2 * p.1.re + 2

/-- The circle of radius `1` about `1` in the picture plane. -/
def firstCircle : Set Slice := {p | p.2 = 0 ∧ (p.1.re - 1) ^ 2 + p.1.im ^ 2 = 1}

/-- The circle of radius `3 / 4` about `-1 / 4` in the plane of the real axis and the height. -/
def secondCircle : Set Slice := {p | p.1.im = 0 ∧ (p.1.re + 1 / 4) ^ 2 + p.2 ^ 2 = 9 / 16}

theorem standardDenom_pos (p : Slice) : 0 < standardDenom p := by
  simp only [standardDenom, sliceSq]
  nlinarith [sq_nonneg (p.1.re - 1 / 5), sq_nonneg p.1.im, sq_nonneg p.2]

theorem contDiff_sliceSq : ContDiff ℝ ∞ sliceSq :=
  (((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).add (contDiff_snd.pow 2)

theorem contDiff_standardDenom : ContDiff ℝ ∞ standardDenom :=
  ((contDiff_const.mul contDiff_sliceSq).sub
    (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst))).add contDiff_const

/-- The numerators of the chart. -/
def standardNum (p : Slice) : E4 :=
  !₂[2 * (2 * sliceSq p + p.1.re - 1), 6 * p.1.im, 3 * (sliceSq p - 2 * p.1.re), 6 * p.2]

/-- The chart, with values in four-space. -/
def standardVec (p : Slice) : E4 := (standardDenom p)⁻¹ • standardNum p

theorem norm_standardVec (p : Slice) : ‖standardVec p‖ = 1 := by
  have hD := standardDenom_pos p
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [standardVec, standardNum]
  field_simp
  simp only [standardDenom, sliceSq]
  ring

/-- **The standard chart.** -/
def standardChart (p : Slice) : S3 :=
  ⟨standardVec p, mem_sphere_zero_iff_norm.2 (norm_standardVec p)⟩

theorem contDiff_standardVec : ContDiff ℝ ∞ standardVec := by
  refine (contDiff_standardDenom.inv fun p => (standardDenom_pos p).ne').smul
    (contDiff_piLp' 2 fun i => ?_)
  have hr : ContDiff ℝ ∞ fun p : Slice => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hi : ContDiff ℝ ∞ fun p : Slice => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  fin_cases i
  · simpa [standardNum] using contDiff_const.mul (((contDiff_const.mul contDiff_sliceSq).add hr).sub
      contDiff_const)
  · simpa [standardNum] using contDiff_const.mul hi
  · simpa [standardNum] using contDiff_const.mul (contDiff_sliceSq.sub (contDiff_const.mul hr))
  · simpa [standardNum] using
      contDiff_const.mul (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Slice → ℝ))

theorem contMDiff_standardChart : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ standardChart :=
  ContMDiff.codRestrict_sphere contDiff_standardVec.contMDiff _

/-- The inverse of the chart. -/
def standardInv (x : E4) : Slice :=
  ((⟨(x 0 - 3 * x 2 + 1) / (5 - 4 * x 0 - 3 * x 2), 3 * x 1 / (5 - 4 * x 0 - 3 * x 2)⟩ : ℂ),
    3 * x 3 / (5 - 4 * x 0 - 3 * x 2))

theorem standardInv_standardVec (p : Slice) : standardInv (standardVec p) = p := by
  have hD := standardDenom_pos p
  have he : 5 - 4 * standardVec p 0 - 3 * standardVec p 2 = 18 / standardDenom p := by
    simp [standardVec, standardNum]
    field_simp
    simp only [standardDenom, sliceSq]
    ring
  rw [standardInv, he]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [standardVec, standardNum] <;> field_simp <;>
    (try simp only [standardDenom, sliceSq]) <;> ring

theorem standardChart_injective : Injective standardChart := fun p p' h => by
  rw [← standardInv_standardVec p, ← standardInv_standardVec p']
  exact congrArg standardInv (congrArg Subtype.val h)

/-- The chart is immersed. -/
theorem standardChart_immersion (p : Slice) :
    Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) standardChart p) := by
  have hden : (5 - 4 * standardVec p 0 - 3 * standardVec p 2) ≠ 0 := by
    intro h
    have hD := standardDenom_pos p
    simp [standardVec, standardNum] at h
    field_simp at h
    simp only [standardDenom, sliceSq] at h
    linarith
  have hinv : DifferentiableAt ℝ standardInv (standardVec p) := by
    have h : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : E4 => x i) (standardVec p) := fun i =>
      (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).differentiableAt
    have e : standardInv = fun x : E4 =>
        ((((x 0 - 3 * x 2 + 1) / (5 - 4 * x 0 - 3 * x 2) : ℝ) : ℂ) +
          ((3 * x 1 / (5 - 4 * x 0 - 3 * x 2) : ℝ) : ℂ) * Complex.I,
          3 * x 3 / (5 - 4 * x 0 - 3 * x 2)) :=
      funext fun x => Prod.ext (Complex.re_add_im _).symm rfl
    rw [e]
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact hden)
  have hd : Injective (fderiv ℝ standardVec p) := by
    refine Function.LeftInverse.injective (g := fderiv ℝ standardInv (standardVec p)) fun v => ?_
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp p hinv (contDiff_standardVec.differentiable (by simp) p),
      show standardInv ∘ standardVec = id from funext standardInv_standardVec, fderiv_id]
    rfl
  intro u v h
  refine hd ?_
  exact (chartDiff_apply isOpen_univ contMDiff_standardChart.contMDiffOn (mem_univ p) u).trans
    ((congrArg (fun w => mvfderiv (𝓡 3) ((↑) : S3 → E4) (standardChart p) w) h).trans
      (chartDiff_apply isOpen_univ contMDiff_standardChart.contMDiffOn (mem_univ p) v).symm)

/-- The chart and its inverse at a point of the two great circles. -/
theorem standardChart_standardInv (x : S3) (hx : ((x : E4) 2 = 0 ∧ (x : E4) 3 = 0) ∨
    ((x : E4) 0 = 0 ∧ (x : E4) 1 = 0)) : standardChart (standardInv x) = x := by
  have hn := EuclideanSpace.real_norm_sq_eq (x : E4)
  rw [Fin.sum_univ_four, norm_eq_of_mem_sphere] at hn
  have hden : (5 - 4 * (x : E4) 0 - 3 * (x : E4) 2) ≠ 0 := by
    intro h
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hn <;>
      simp only [a, mul_zero, sub_zero] at h <;> nlinarith
  have hS : standardDenom (standardInv x) = 18 / (5 - 4 * (x : E4) 0 - 3 * (x : E4) 2) := by
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;>
      simp [standardDenom, sliceSq, standardInv, a, b] at hn hden ⊢
    · have hden' : 5 - (x : E4) 0 * 4 ≠ 0 := by rwa [mul_comm]
      field_simp
      linear_combination (-45) * hn
    · field_simp
      linear_combination (-45) * hn
  refine Subtype.ext ?_
  show (standardDenom (standardInv x))⁻¹ • standardNum (standardInv x) = (x : E4)
  rw [hS]
  ext i
  fin_cases i <;> simp [standardNum, sliceSq, standardInv] <;> field_simp <;>
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b] at hn ⊢ <;>
    first
      | linear_combination (-36) * hn
      | linear_combination (-27) * hn
      | linear_combination (0 : ℝ) * hn

/-- **The image of the first circle.** -/
theorem standardChart_image_firstCircle :
    standardChart '' firstCircle = {x : S3 | (x : E4) 2 = 0 ∧ (x : E4) 3 = 0} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hz, hc⟩, rfl⟩
    have hS : sliceSq p - 2 * p.1.re = 0 := by simp only [sliceSq, hz]; linarith
    constructor <;> simp [standardChart, standardVec, standardNum, hz, hS]
  · intro hx
    refine ⟨standardInv x, ?_, standardChart_standardInv x (.inl hx)⟩
    have hn := EuclideanSpace.real_norm_sq_eq (x : E4)
    rw [Fin.sum_univ_four, norm_eq_of_mem_sphere, hx.1, hx.2] at hn
    have hden : (5 - 4 * (x : E4) 0) ≠ 0 := by intro h; nlinarith
    refine ⟨by simp [standardInv, hx.2], ?_⟩
    have hden' : 5 - (x : E4) 0 * 4 ≠ 0 := by rwa [mul_comm]
    simp [standardInv, hx.1]
    field_simp
    linear_combination (-9) * hn

/-- **The image of the second circle.** -/
theorem standardChart_image_secondCircle :
    standardChart '' secondCircle = {x : S3 | (x : E4) 0 = 0 ∧ (x : E4) 1 = 0} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hy, hc⟩, rfl⟩
    have hS : 2 * sliceSq p + p.1.re - 1 = 0 := by simp only [sliceSq, hy]; linarith
    constructor <;> simp [standardChart, standardVec, standardNum, hy, hS]
  · intro hx
    refine ⟨standardInv x, ?_, standardChart_standardInv x (.inr hx)⟩
    have hn := EuclideanSpace.real_norm_sq_eq (x : E4)
    rw [Fin.sum_univ_four, norm_eq_of_mem_sphere, hx.1, hx.2] at hn
    have hden : (5 - 3 * (x : E4) 2) ≠ 0 := by intro h; nlinarith
    refine ⟨by simp [standardInv, hx.2], ?_⟩
    simp [standardInv, hx.1]
    field_simp
    linear_combination (-2304) * hn

/-- The derivative along a line on which the numerators change to first order by `d`. -/
theorem chartDiff_standardChart {p v : Slice} {d : E4}
    (hS : 2 * p.1.re * v.1.re + 2 * p.1.im * v.1.im + 2 * p.2 * v.2 = 0) (hv : v.1.re = 0)
    (hd : d = !₂[0, 6 * v.1.im, 0, 6 * v.2]) :
    chartDiff standardChart p v = (standardDenom p)⁻¹ • d := by
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h1 := (contDiff_standardVec.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  have him : HasDerivAt (fun s : ℝ => p.1.im + s * v.1.im) v.1.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1.im).const_add p.1.im
  have hz : HasDerivAt (fun s : ℝ => p.2 + s * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
  have hsq : HasDerivAt (fun s : ℝ => sliceSq (p + s • v)) 0 0 := by
    have h := (((hasDerivAt_const (0 : ℝ) (p.1.re ^ 2)).add (him.pow 2)).add (hz.pow 2))
    have e : (fun s : ℝ => sliceSq (p + s • v)) =
        fun s => p.1.re ^ 2 + (p.1.im + s * v.1.im) ^ 2 + (p.2 + s * v.2) ^ 2 :=
      funext fun s => by simp [sliceSq, hv]
    rw [e]
    refine h.congr_deriv ?_
    simp [hv] at hS ⊢
    linarith
  have hD : HasDerivAt (fun s : ℝ => (standardDenom (p + s • v))⁻¹) 0 0 := by
    have e : (fun s : ℝ => standardDenom (p + s • v)) =
        fun s => 5 * sliceSq (p + s • v) - 2 * p.1.re + 2 :=
      funext fun s => by simp [standardDenom, hv]
    have h : HasDerivAt (fun s : ℝ => standardDenom (p + s • v)) 0 0 := by
      rw [e]
      simpa using ((hsq.const_mul 5).sub_const (2 * p.1.re)).add_const 2
    simpa using h.fun_inv (standardDenom_pos _).ne'
  ext i
  have hi := ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
  refine hi.unique ?_
  have e : ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ) ∘ standardVec ∘ fun s : ℝ => p + s • v) =
      fun s => (standardDenom (p + s • v))⁻¹ * standardNum (p + s • v) i :=
    funext fun s => by simp [standardVec]
  rw [e]
  have hn : HasDerivAt (fun s : ℝ => standardNum (p + s • v) i) (d i) 0 := by
    subst hd
    fin_cases i
    · simpa [standardNum, hv] using
        (((hsq.const_mul 2).add_const p.1.re).sub_const 1).const_mul (2 : ℝ)
    · simpa [standardNum] using him.const_mul (6 : ℝ)
    · simpa [standardNum, hv] using (hsq.sub_const (2 * p.1.re)).const_mul (3 : ℝ)
    · simpa [standardNum] using hz.const_mul (6 : ℝ)
  exact (hD.mul hn).congr_deriv (by simp)

/-- **The normal of the picture plane goes to a constant vector along the first circle.** -/
theorem chartDiff_standardChart_first {p : Slice} (hp : p ∈ firstCircle) :
    chartDiff standardChart p ((0 : ℂ), standardDenom p / 6) = EuclideanSpace.single 3 1 := by
  rw [chartDiff_standardChart (by simp [hp.1]) rfl rfl]
  ext i
  fin_cases i <;> simp
  field_simp [(standardDenom_pos p).ne']

/-- **The normal of the second plane goes to a constant vector along the second circle.** -/
theorem chartDiff_standardChart_second {p : Slice} (hp : p ∈ secondCircle) :
    chartDiff standardChart p (((standardDenom p / 6 : ℝ) : ℂ) * Complex.I, (0 : ℝ)) =
      EuclideanSpace.single 1 1 := by
  rw [chartDiff_standardChart (by simp [hp.1]) (by simp) rfl]
  ext i
  fin_cases i <;> simp
  field_simp [(standardDenom_pos p).ne']

end Lasagna.Winding

end
