/-
A chart of the cotangent bundle of the three-sphere around the ends of the conormal of a knot.
-/
import Canon.Geometry.Conifold.CotangentSphere
import Canon.Lemmas.Geometry.Conifold.NormalFrame
import Canon.Lemmas.Analysis.ThinTube
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A chart at the ends of the conormal

For a frame `γ, T, e₁, e₂` along a knot, the point `(θ, y, s, z)` is sent to the covector of norm
`e^s` at the normalised point `γ θ + y₁ e₁ + y₂ e₂` in the direction of the orthogonal projection
of `(1 - |z|²) T + 2 z₁ e₁ + 2 z₂ e₂`.  The curve `y = 0, |z| = 1` at `s = 0` gives the unit
conormal, the disc `|z| < 1` the conormal shifted along the velocity.

## Main definitions

* `ConifoldTransition.chartMap`: the chart.

## Main results

* `ConifoldTransition.chartMap_mem`, `ConifoldTransition.chartMap_add_radial`: it lies in the
  cotangent bundle and turns translation of `s` into the Liouville flow.
* `ConifoldTransition.chartMap_displaced`: the shifted conormal moved out by the flow.
* `ConifoldTransition.IsKnotFrame.exists_chart_radius`: for small `y` it is an injective
  immersion up to the period.
-/

open scoped ContDiff RealInnerProductSpace
open Real

noncomputable section

namespace ConifoldTransition

/-- The point `γ θ + y₁ e₁ + y₂ e₂` of the normal plane of the knot. -/
def normalPoint (γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (θ : ℝ) (y : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  γ θ + y.re • e₁ θ + y.im • e₂ θ

/-- The normal point moved to the sphere. -/
def chartBase (γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (θ : ℝ) (y : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  ‖normalPoint γ e₁ e₂ θ y‖⁻¹ • normalPoint γ e₁ e₂ θ y

/-- The vector `(1 - |z|²) T + 2 z₁ e₁ + 2 z₂ e₂`, of stereographic coordinate `z`. -/
def stereoVector (T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (θ : ℝ) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  (1 - ‖z‖ ^ 2) • T θ + (2 * z.re) • e₁ θ + (2 * z.im) • e₂ θ

/-- The stereographic vector made orthogonal to the base point. -/
def chartVector (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (θ : ℝ) (y z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  stereoVector T e₁ e₂ θ z -
    ⟪chartBase γ e₁ e₂ θ y, stereoVector T e₁ e₂ θ z⟫ • chartBase γ e₁ e₂ θ y

/-- The chart `(θ, y, s, z) ↦ (q, e^s P)` around the ends of the conormal. -/
def chartMap (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ × ℂ × ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (chartBase γ e₁ e₂ x.1 x.2.1,
    exp x.2.2.1 • ‖chartVector γ T e₁ e₂ x.1 x.2.1 x.2.2.2‖⁻¹ •
      chartVector γ T e₁ e₂ x.1 x.2.1 x.2.2.2)

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}

namespace IsKnotFrame

variable (hF : IsKnotFrame γ T e₁ e₂)
include hF

/-- The scalar products in the frame. -/
theorem inner_table (t : ℝ) :
    ‖γ t‖ = 1 ∧ ‖T t‖ = 1 ∧ ‖e₁ t‖ = 1 ∧ ‖e₂ t‖ = 1 ∧ ⟪γ t, T t⟫ = 0 ∧ ⟪γ t, e₁ t⟫ = 0 ∧
      ⟪γ t, e₂ t⟫ = 0 ∧ ⟪T t, e₁ t⟫ = 0 ∧ ⟪T t, e₂ t⟫ = 0 ∧ ⟪e₁ t, e₂ t⟫ = 0 := by
  have h := hF.orthonormal t
  exact ⟨h.1 0, h.1 1, h.1 2, h.1 3, h.2 (i := 0) (j := 1) (by decide),
    h.2 (i := 0) (j := 2) (by decide), h.2 (i := 0) (j := 3) (by decide),
    h.2 (i := 1) (j := 2) (by decide), h.2 (i := 1) (j := 3) (by decide),
    h.2 (i := 2) (j := 3) (by decide)⟩

/-- The norm of a combination of the frame. -/
theorem norm_sq_combination (t a b c d : ℝ) :
    ‖a • γ t + b • T t + c • e₁ t + d • e₂ t‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  obtain ⟨n0, n1, n2, n3, h01, h02, h03, h12, h13, h23⟩ := hF.inner_table t
  have hs : ∀ {v : EuclideanSpace ℝ (Fin 4)}, ‖v‖ = 1 → ⟪v, v⟫ = 1 := fun {v} hv => by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hs n0, hs n1, hs n2, hs n3, h01, h02, h03, h12, h13, h23,
    real_inner_comm (γ t) (T t), real_inner_comm (γ t) (e₁ t), real_inner_comm (γ t) (e₂ t),
    real_inner_comm (T t) (e₁ t), real_inner_comm (T t) (e₂ t), real_inner_comm (e₁ t) (e₂ t)]
  ring

theorem norm_sq_normalPoint (θ : ℝ) (y : ℂ) :
    ‖normalPoint γ e₁ e₂ θ y‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
  have h := hF.norm_sq_combination θ 1 0 y.re y.im
  simp only [one_smul, zero_smul, add_zero] at h
  rw [normalPoint, h, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem normalPoint_ne_zero (θ : ℝ) (y : ℂ) : normalPoint γ e₁ e₂ θ y ≠ 0 := fun h => by
  have := hF.norm_sq_normalPoint θ y
  rw [h, norm_zero] at this
  nlinarith [sq_nonneg ‖y‖]

theorem norm_chartBase (θ : ℝ) (y : ℂ) : ‖chartBase γ e₁ e₂ θ y‖ = 1 := by
  rw [chartBase]
  exact norm_smul_inv_norm (𝕜 := ℝ) (hF.normalPoint_ne_zero θ y)

theorem chartBase_zero (θ : ℝ) : chartBase γ e₁ e₂ θ 0 = γ θ := by
  simp [chartBase, normalPoint, (hF.inner_table θ).1]

theorem inner_curve_stereoVector (θ : ℝ) (z : ℂ) :
    ⟪γ θ, stereoVector T e₁ e₂ θ z⟫ = 0 := by
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := hF.inner_table θ
  simp [stereoVector, inner_add_right, real_inner_smul_right, h1, h2, h3]

theorem inner_curve_chartBase_ne_zero (θ : ℝ) (y : ℂ) :
    ⟪γ θ, chartBase γ e₁ e₂ θ y⟫ ≠ 0 := by
  obtain ⟨h0, -, -, -, -, h2, h3, -⟩ := hF.inner_table θ
  rw [chartBase, real_inner_smul_right]
  refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hF.normalPoint_ne_zero θ y))) ?_
  simp [normalPoint, inner_add_right, real_inner_smul_right, h0, h2, h3]

theorem norm_sq_stereoVector (θ : ℝ) (z : ℂ) :
    ‖stereoVector T e₁ e₂ θ z‖ ^ 2 = (1 + ‖z‖ ^ 2) ^ 2 := by
  have h := hF.norm_sq_combination θ 0 (1 - ‖z‖ ^ 2) (2 * z.re) (2 * z.im)
  simp only [zero_smul, zero_add] at h
  rw [stereoVector, h, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_stereoVector (θ : ℝ) (z : ℂ) : ‖stereoVector T e₁ e₂ θ z‖ = 1 + ‖z‖ ^ 2 := by
  rw [← sqrt_sq (norm_nonneg (stereoVector T e₁ e₂ θ z)), hF.norm_sq_stereoVector,
    sqrt_sq (by positivity)]

theorem chartVector_ne_zero (θ : ℝ) (y z : ℂ) : chartVector γ T e₁ e₂ θ y z ≠ 0 := fun h => by
  rw [chartVector] at h
  have h1 := sub_eq_zero.1 h
  have h2 := congrArg (fun v => ⟪γ θ, v⟫) h1
  simp only [hF.inner_curve_stereoVector, real_inner_smul_right] at h2
  rw [(mul_eq_zero.1 h2.symm).resolve_right (hF.inner_curve_chartBase_ne_zero θ y),
    zero_smul] at h1
  have h3 := hF.norm_stereoVector θ z
  rw [h1, norm_zero] at h3
  nlinarith [sq_nonneg ‖z‖]

/-- The chart lies in the cotangent bundle at norm `e^s`. -/
theorem chartMap_mem (x : ℝ × ℂ × ℝ × ℂ) :
    chartMap γ T e₁ e₂ x ∈ cotangentSphere ∧ ‖(chartMap γ T e₁ e₂ x).2‖ = exp x.2.2.1 := by
  have h1 := hF.norm_chartBase x.1 x.2.1
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · simp only [chartMap, chartVector, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq, h1]
    ring
  · simp only [chartMap]
    rw [norm_smul, show ‖(‖chartVector γ T e₁ e₂ x.1 x.2.1 x.2.2.2‖⁻¹ •
      chartVector γ T e₁ e₂ x.1 x.2.1 x.2.2.2)‖ = 1 from
        norm_smul_inv_norm (𝕜 := ℝ) (hF.chartVector_ne_zero _ _ _),
      mul_one, norm_of_nonneg (exp_pos _).le]

theorem chartMap_snd_ne_zero (x : ℝ × ℂ × ℝ × ℂ) : (chartMap γ T e₁ e₂ x).2 ≠ 0 := fun h => by
  have := (hF.chartMap_mem x).2
  rw [h, norm_zero] at this
  exact (exp_pos x.2.2.1).ne this

theorem contDiff_normalPoint :
    ContDiff ℝ ∞ fun x : ℝ × ℂ => normalPoint γ e₁ e₂ x.1 x.2 := by
  simp only [normalPoint]
  exact ((hF.contDiff_curve.comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul (hF.contDiff_normal₁.comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hF.contDiff_normal₂.comp contDiff_fst))

theorem contDiff_chartBase : ContDiff ℝ ∞ fun x : ℝ × ℂ => chartBase γ e₁ e₂ x.1 x.2 := by
  simp only [chartBase]
  exact ((hF.contDiff_normalPoint.norm ℝ fun x => hF.normalPoint_ne_zero x.1 x.2).inv
    fun x => norm_ne_zero_iff.2 (hF.normalPoint_ne_zero x.1 x.2)).smul hF.contDiff_normalPoint

theorem contDiff_chartVector :
    ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => chartVector γ T e₁ e₂ x.1 x.2.1 x.2.2 := by
  have hθ : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => x.1 := contDiff_fst
  have hz : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => x.2.2 := contDiff_snd.snd
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => x.2.2.re := Complex.reCLM.contDiff.comp hz
  have him : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => x.2.2.im := Complex.imCLM.contDiff.comp hz
  have hn : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => ‖x.2.2‖ ^ 2 := hz.norm_sq ℝ
  have hT : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => T x.1 := hF.contDiff_tangent.comp hθ
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => e₁ x.1 := hF.contDiff_normal₁.comp hθ
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => e₂ x.1 := hF.contDiff_normal₂.comp hθ
  have hN : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => stereoVector T e₁ e₂ x.1 x.2.2 := by
    simp only [stereoVector]
    exact (((contDiff_const.sub hn).smul hT).add ((contDiff_const.mul hre).smul h1)).add
      ((contDiff_const.mul him).smul h2)
  have hp : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => (x.1, x.2.1) := hθ.prodMk contDiff_snd.fst
  have hB : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => chartBase γ e₁ e₂ x.1 x.2.1 := by
    have h := hF.contDiff_chartBase.comp hp
    simpa only [Function.comp_def] using h
  have hi : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ =>
      ⟪chartBase γ e₁ e₂ x.1 x.2.1, stereoVector T e₁ e₂ x.1 x.2.2⟫ := hB.inner ℝ hN
  simp only [chartVector]
  exact hN.sub (hi.smul hB)

/-- The chart is smooth everywhere. -/
theorem contDiff_chartMap : ContDiff ℝ ∞ (chartMap γ T e₁ e₂) := by
  have hp : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ × ℂ => (x.1, x.2.1, x.2.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.snd)
  have hp' : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ × ℂ => (x.1, x.2.1) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hV : ContDiff ℝ ∞
      fun x : ℝ × ℂ × ℝ × ℂ => chartVector γ T e₁ e₂ x.1 x.2.1 x.2.2.2 :=
    (by
      have h := hF.contDiff_chartVector.comp hp
      simpa only [Function.comp_def] using h)
  have hB : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ × ℂ => chartBase γ e₁ e₂ x.1 x.2.1 := by
    have h := hF.contDiff_chartBase.comp hp'
    simpa only [Function.comp_def] using h
  have hne : ∀ x : ℝ × ℂ × ℝ × ℂ, chartVector γ T e₁ e₂ x.1 x.2.1 x.2.2.2 ≠ 0 := fun x =>
    hF.chartVector_ne_zero _ _ _
  have hni : ContDiff ℝ ∞
      fun x : ℝ × ℂ × ℝ × ℂ => ‖chartVector γ T e₁ e₂ x.1 x.2.1 x.2.2.2‖⁻¹ :=
    (hV.norm ℝ hne).inv fun x => norm_ne_zero_iff.2 (hne x)
  have hexp : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ × ℂ => exp x.2.2.1 := contDiff_snd.snd.fst.exp
  exact hB.prodMk (hexp.smul (hni.smul hV))

/-- The chart has period `2π` in `θ`. -/
theorem chartMap_periodic (x : ℝ × ℂ × ℝ × ℂ) :
    chartMap γ T e₁ e₂ (x + (2 * π, 0, 0, 0)) = chartMap γ T e₁ e₂ x := by
  simp [chartMap, chartVector, chartBase, normalPoint, stereoVector, hF.periodic_curve x.1,
    hF.periodic_tangent x.1, hF.periodic_normal₁ x.1, hF.periodic_normal₂ x.1]

/-- Over the knot the chart is stereographic projection. -/
theorem chartMap_curve (θ s : ℝ) (z : ℂ) :
    chartMap γ T e₁ e₂ (θ, 0, s, z) =
      (γ θ, exp s • (1 + ‖z‖ ^ 2)⁻¹ • stereoVector T e₁ e₂ θ z) := by
  have h : chartVector γ T e₁ e₂ θ 0 z = stereoVector T e₁ e₂ θ z := by
    rw [chartVector, hF.chartBase_zero, hF.inner_curve_stereoVector, zero_smul, sub_zero]
  simp only [chartMap, hF.chartBase_zero, h, hF.norm_stereoVector]

/-- The unit conormal in the chart. -/
theorem chartMap_unit (θ φ : ℝ) :
    chartMap γ T e₁ e₂ (θ, 0, 0, Complex.exp (φ * Complex.I)) =
      (γ θ, cos φ • e₁ θ + sin φ • e₂ θ) := by
  rw [hF.chartMap_curve, stereoVector, Complex.norm_exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp [smul_smul]
  ring_nf

/-- The shifted conormal moved out by the time `τ` in the chart. -/
theorem chartMap_displaced (τ t : ℝ) (v : ℂ) :
    chartMap γ T e₁ e₂ (t, 0, τ + log (1 + ‖v‖ ^ 2) / 2,
        (√(1 + ‖v‖ ^ 2) + 1)⁻¹ • v) =
      liouvilleFlow τ (γ t, T t + v.re • e₁ t + v.im • e₂ t) := by
  rw [hF.chartMap_curve]
  refine Prod.ext rfl ?_
  have hpos : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have hexp : exp (τ + log (1 + ‖v‖ ^ 2) / 2) = exp τ * √(1 + ‖v‖ ^ 2) := by
    rw [exp_add, sqrt_eq_rpow, rpow_def_of_pos hpos]
    ring_nf
  have hr : √(1 + ‖v‖ ^ 2) ^ 2 = 1 + ‖v‖ ^ 2 := sq_sqrt hpos.le
  have hr0 : 0 < √(1 + ‖v‖ ^ 2) := sqrt_pos.2 hpos
  generalize hrdef : √(1 + ‖v‖ ^ 2) = r at hexp hr hr0
  have hz : ‖(r + 1)⁻¹ • v‖ ^ 2 = (r ^ 2 - 1) / (r + 1) ^ 2 := by
    rw [norm_smul, mul_pow, norm_of_nonneg (by positivity), hr, inv_pow]
    field_simp
    ring
  have h1 : (0 : ℝ) < r + 1 := by linarith
  have h2 : (1 + ‖(r + 1)⁻¹ • v‖ ^ 2)⁻¹ = (r + 1) / (2 * r) := by
    rw [hz, show 1 + (r ^ 2 - 1) / (r + 1) ^ 2 = 2 * r / (r + 1) by field_simp; ring, inv_div]
  have h3 : 1 - ‖(r + 1)⁻¹ • v‖ ^ 2 = 2 / (r + 1) := by rw [hz]; field_simp; ring
  simp only [liouvilleFlow, stereoVector, hexp, h2, h3, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  match_scalars <;> field_simp

/-- The stereographic vector determines `z` up to a positive factor. -/
theorem stereoVector_eq_smul {θ : ℝ} {z z' : ℂ} {μ : ℝ} (hμ : 0 < μ)
    (h : stereoVector T e₁ e₂ θ z' = μ • stereoVector T e₁ e₂ θ z) : z' = z := by
  have h0 : (0 : ℝ) • γ θ + ((1 - ‖z'‖ ^ 2) - μ * (1 - ‖z‖ ^ 2)) • T θ +
      (2 * z'.re - μ * (2 * z.re)) • e₁ θ + (2 * z'.im - μ * (2 * z.im)) • e₂ θ = 0 := by
    rw [← sub_eq_zero.2 h]
    simp only [stereoVector]
    module
  have h1 := hF.norm_sq_combination θ 0 ((1 - ‖z'‖ ^ 2) - μ * (1 - ‖z‖ ^ 2))
    (2 * z'.re - μ * (2 * z.re)) (2 * z'.im - μ * (2 * z.im))
  rw [h0, norm_zero] at h1
  have a0 : (1 - ‖z'‖ ^ 2) - μ * (1 - ‖z‖ ^ 2) = 0 := by nlinarith
  have a1 : z'.re = μ * z.re := by nlinarith
  have a2 : z'.im = μ * z.im := by nlinarith
  have hn : ‖z'‖ ^ 2 = μ ^ 2 * ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, a1, a2]
    ring
  have hfac : (1 - μ) * (1 + μ * ‖z‖ ^ 2) = 0 := by rw [hn] at a0; linear_combination a0
  have hμ1 : μ = 1 := by
    have := (mul_eq_zero.1 hfac).resolve_right (by positivity)
    linarith
  exact Complex.ext (by rw [a1, hμ1, one_mul]) (by rw [a2, hμ1, one_mul])

/-- The tube map `(θ, (y, ρ)) ↦ (1 + ρ) q`. -/
theorem hasDerivAt_tube (t a c : ℝ) (b : ℂ) :
    HasDerivAt (fun r : ℝ => (1 + r * c) • chartBase γ e₁ e₂ (t + r * a) ((r : ℂ) * b))
      (c • γ t + a • deriv γ t + b.re • e₁ t + b.im • e₂ t) 0 := by
  have hl : ∀ k d : ℝ, HasDerivAt (fun r : ℝ => d + r * k) k 0 := fun k d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add d
  have hm : ∀ k : ℝ, HasDerivAt (fun r : ℝ => r * k) k 0 := fun k => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const k
  have hcurve : ∀ f : ℝ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ f →
      HasDerivAt (fun r : ℝ => f (t + r * a)) (a • deriv f t) 0 := fun f hf =>
    (hf.differentiable (by simp) t).hasDerivAt.scomp_of_eq 0 (hl a t) (by simp)
  have hQ : HasDerivAt (fun r : ℝ => normalPoint γ e₁ e₂ (t + r * a) ((r : ℂ) * b))
      (a • deriv γ t + b.re • e₁ t + b.im • e₂ t) 0 := by
    have := ((hcurve γ hF.contDiff_curve).add
      ((hm b.re).smul (hcurve e₁ hF.contDiff_normal₁))).add
      ((hm b.im).smul (hcurve e₂ hF.contDiff_normal₂))
    simpa [normalPoint, Pi.add_def, Pi.smul_def'] using this
  have hn : HasDerivAt (fun r : ℝ => ‖normalPoint γ e₁ e₂ (t + r * a) ((r : ℂ) * b)‖⁻¹) 0 0 := by
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2 * ‖b‖ ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖b‖ ^ 2)).const_add 1
    have h2 := (h1.sqrt (by simp)).inv (by simp)
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    show ‖normalPoint γ e₁ e₂ (t + r * a) ((r : ℂ) * b)‖⁻¹ = (√(1 + r ^ 2 * ‖b‖ ^ 2))⁻¹
    rw [← sqrt_sq (norm_nonneg (normalPoint γ e₁ e₂ (t + r * a) ((r : ℂ) * b))),
      hF.norm_sq_normalPoint, norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs]
  simp only [chartBase]
  refine ((hl c 1).smul (hn.smul hQ)).congr_deriv ?_
  simp [normalPoint, (hF.inner_table t).1]
  abel

/-- The thickened tube `(θ, (y, ρ)) ↦ (1 + ρ) q`. -/
def thickTube (γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (p : ℝ × (ℂ × ℝ)) :
    EuclideanSpace ℝ (Fin 4) :=
  (1 + p.2.2) • chartBase γ e₁ e₂ p.1 p.2.1

theorem contDiff_thickTube : ContDiff ℝ ∞ (thickTube γ e₁ e₂) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => 1 + p.2.2 :=
    contDiff_const.add contDiff_snd.snd
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => (p.1, p.2.1) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have h := hF.contDiff_chartBase.comp hp
  simp only [Function.comp_def] at h
  exact h1.smul h

theorem thickTube_periodic (t : ℝ) (v : ℂ × ℝ) :
    thickTube γ e₁ e₂ (t + 2 * π, v) = thickTube γ e₁ e₂ (t, v) := by
  simp [thickTube, chartBase, normalPoint, hF.periodic_curve t, hF.periodic_normal₁ t,
    hF.periodic_normal₂ t]

/-- The thickened tube is immersed along the knot. -/
theorem injective_fderiv_thickTube (t : ℝ) :
    Function.Injective (fderiv ℝ (thickTube γ e₁ e₂) (t, 0)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b, c⟩ h
  have hline : HasDerivAt (fun r : ℝ => ((t, 0) : ℝ × ℂ × ℝ) + r • (a, b, c)) (a, b, c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, b, c)).const_add ((t, 0) : ℝ × ℂ × ℝ)
  have h1 := (hF.contDiff_thickTube.differentiable (by simp)
    (t, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [h] at h1
  have h2 := h1.unique ((hF.hasDerivAt_tube t a c b).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => by simp [thickTube, Complex.real_smul]))
  have h3 := hF.norm_sq_combination t c (a * ‖deriv γ t‖) b.re b.im
  rw [mul_smul, ← hF.deriv_eq t, ← h2, norm_zero] at h3
  have hc : c = 0 := by nlinarith
  have ha : a * ‖deriv γ t‖ = 0 := by nlinarith
  have hb1 : b.re = 0 := by nlinarith
  have hb2 : b.im = 0 := by nlinarith
  exact Prod.ext ((mul_eq_zero.1 ha).resolve_right (norm_ne_zero_iff.2 (hF.deriv_ne_zero t)))
    (Prod.ext (Complex.ext hb1 hb2) hc)

/-- Only radial multiples of the stereographic vector are derivatives of it along `z`. -/
theorem eq_zero_of_deriv_stereoVector (θ lam κ : ℝ) (y z d : ℂ)
    (h : -(2 * ⟪z, d⟫) • T θ + (2 * d.re) • e₁ θ + (2 * d.im) • e₂ θ =
      lam • stereoVector T e₁ e₂ θ z + κ • chartBase γ e₁ e₂ θ y) : d = 0 := by
  obtain ⟨-, -, -, -, i1, i2, i3, -⟩ := hF.inner_table θ
  have hκ : κ = 0 := by
    have h7 := congrArg (fun v => ⟪γ θ, v⟫) h
    simp only [inner_add_right, real_inner_smul_right, i1, i2, i3,
      hF.inner_curve_stereoVector, mul_zero, zero_add, add_zero] at h7
    exact (mul_eq_zero.1 h7.symm).resolve_right (hF.inner_curve_chartBase_ne_zero θ y)
  rw [hκ, zero_smul, add_zero] at h
  have h8 : (0 : ℝ) • γ θ + (-(2 * ⟪z, d⟫) - lam * (1 - ‖z‖ ^ 2)) • T θ +
      (2 * d.re - lam * (2 * z.re)) • e₁ θ + (2 * d.im - lam * (2 * z.im)) • e₂ θ = 0 := by
    rw [← sub_eq_zero.2 h]
    simp only [stereoVector]
    module
  have h9 := hF.norm_sq_combination θ 0 (-(2 * ⟪z, d⟫) - lam * (1 - ‖z‖ ^ 2))
    (2 * d.re - lam * (2 * z.re)) (2 * d.im - lam * (2 * z.im))
  rw [h8, norm_zero] at h9
  have a0 : -(2 * ⟪z, d⟫) - lam * (1 - ‖z‖ ^ 2) = 0 := by nlinarith
  have a1 : d.re = lam * z.re := by nlinarith
  have a2 : d.im = lam * z.im := by nlinarith
  have hlam : lam = 0 := by
    rw [Complex.inner, Complex.sq_norm, Complex.normSq_apply] at a0
    simp [a1, a2] at a0
    have h10 : lam * (1 + (z.re * z.re + z.im * z.im)) = 0 := by linear_combination -a0
    exact (mul_eq_zero.1 h10).resolve_right (by nlinarith)
  exact Complex.ext (by simp [a1, hlam]) (by simp [a2, hlam])

/-- The covector of the chart is immersed in `(s, z)`. -/
theorem eq_zero_of_hasDerivAt_covector (θ s c : ℝ) (y z d : ℂ)
    (h : HasDerivAt (fun r : ℝ => exp (s + r * c) •
      ‖chartVector γ T e₁ e₂ θ y (z + r • d)‖⁻¹ • chartVector γ T e₁ e₂ θ y (z + r • d))
      0 0) : c = 0 ∧ d = 0 := by
  set q := chartBase γ e₁ e₂ θ y with hq
  set N : ℝ → EuclideanSpace ℝ (Fin 4) := fun r => stereoVector T e₁ e₂ θ (z + r • d) with hNdef
  set D := -(2 * ⟪z, d⟫) • T θ + (2 * d.re) • e₁ θ + (2 * d.im) • e₂ θ with hDdef
  have hN : HasDerivAt N D 0 := by
    have hl : HasDerivAt (fun r : ℝ => z + r • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    have := (((hl.norm_sq.const_sub 1).smul_const (T θ)).add
      (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hl).const_mul 2).smul_const (e₁ θ))).add
      (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hl).const_mul 2).smul_const (e₂ θ))
    simpa [hNdef, hDdef, stereoVector, Pi.add_def, Function.comp_def] using this
  set R : ℝ → EuclideanSpace ℝ (Fin 4) := fun r => chartVector γ T e₁ e₂ θ y (z + r • d)
    with hRdef
  have hR : HasDerivAt R (D - ⟪q, D⟫ • q) 0 := by
    have h1 : R = fun r => N r - (innerSL ℝ q (N r)) • q := by
      funext r
      simp [hRdef, hNdef, hq, chartVector]
    rw [h1]
    exact hN.sub ((((innerSL ℝ q)).hasFDerivAt.comp_hasDerivAt 0 hN).smul_const q)
  have hR0 : R 0 ≠ 0 := hF.chartVector_ne_zero θ y _
  obtain ⟨μ, hμ⟩ : ∃ μ, HasDerivAt (fun r => ‖R r‖⁻¹) μ 0 :=
    ⟨_, ((hR.differentiableAt.norm ℝ hR0).inv (norm_ne_zero_iff.2 hR0)).hasDerivAt⟩
  have he : HasDerivAt (fun r : ℝ => exp (s + r * c)) (exp s * c) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add s).exp
  have h4 := h.unique (he.smul (hμ.smul hR))
  simp only [zero_mul, add_zero] at h4
  have hd : d = 0 := by
    have hne : exp s * ‖R 0‖⁻¹ ≠ 0 :=
      mul_ne_zero (exp_pos s).ne' (inv_ne_zero (norm_ne_zero_iff.2 hR0))
    set m := (exp s * c * ‖R 0‖⁻¹ + exp s * μ) / (exp s * ‖R 0‖⁻¹)
    have h6 : D - ⟪q, D⟫ • q + m • R 0 = 0 := by
      refine smul_right_injective _ hne ?_
      simp only [smul_zero]
      rw [h4]
      simp only [m, smul_add, smul_smul, mul_div_cancel₀ _ hne]
      module
    refine hF.eq_zero_of_deriv_stereoVector θ (-m) (⟪q, D⟫ + m * ⟪q, N 0⟫) y z d ?_
    rw [← hq, ← sub_eq_zero, ← h6, hDdef]
    simp only [hRdef, hNdef, hq, chartVector, zero_smul, add_zero]
    module
  subst hd
  refine ⟨?_, rfl⟩
  have h10 : HasDerivAt (fun r : ℝ => exp (s + r * c) • ‖R r‖⁻¹ • R r)
      ((exp s * c) • ‖R 0‖⁻¹ • R 0) 0 := by
    refine (he.smul_const (‖R 0‖⁻¹ • R 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => ?_)
    simp [hRdef]
  rcases smul_eq_zero.1 (h.unique h10).symm with h' | h'
  · exact (mul_eq_zero.1 h').resolve_left (exp_pos s).ne'
  · exact absurd h' (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hR0)) hR0)

/-- At given `θ` and `y` the covector determines `z`. -/
theorem eq_of_chartVector_direction (θ : ℝ) (y z z' : ℂ)
    (h : ‖chartVector γ T e₁ e₂ θ y z‖⁻¹ • chartVector γ T e₁ e₂ θ y z =
      ‖chartVector γ T e₁ e₂ θ y z'‖⁻¹ • chartVector γ T e₁ e₂ θ y z') : z' = z := by
  set μ := ‖chartVector γ T e₁ e₂ θ y z'‖ * ‖chartVector γ T e₁ e₂ θ y z‖⁻¹ with hμdef
  have hn : ∀ w, 0 < ‖chartVector γ T e₁ e₂ θ y w‖ := fun w =>
    norm_pos_iff.2 (hF.chartVector_ne_zero θ y w)
  have hμ : 0 < μ := mul_pos (hn z') (inv_pos.2 (hn z))
  have hVμ : chartVector γ T e₁ e₂ θ y z' = μ • chartVector γ T e₁ e₂ θ y z := by
    rw [hμdef, mul_smul, h, smul_smul, mul_inv_cancel₀ (hn z').ne', one_smul]
  simp only [chartVector] at hVμ
  have h4 := congrArg (fun v => ⟪γ θ, v⟫) hVμ
  simp only [inner_sub_right, real_inner_smul_right, hF.inner_curve_stereoVector] at h4
  have h5 : ⟪chartBase γ e₁ e₂ θ y, stereoVector T e₁ e₂ θ z'⟫ =
      μ * ⟪chartBase γ e₁ e₂ θ y, stereoVector T e₁ e₂ θ z⟫ :=
    mul_right_cancel₀ (hF.inner_curve_chartBase_ne_zero θ y) (by linear_combination -h4)
  refine hF.stereoVector_eq_smul (θ := θ) hμ ?_
  rw [h5, ← sub_eq_zero] at hVμ
  rw [← sub_eq_zero, ← hVμ]
  module

/-- **The chart near the conormal.**  For small `y` the chart is injective up to the period and
an immersion. -/
theorem exists_chart_radius :
    ∃ r > 0, r ≤ 1 ∧
      (∀ x : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r →
        Function.Injective (fderiv ℝ (chartMap γ T e₁ e₂) x)) ∧
      ∀ x x' : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r → ‖x'.2.1‖ < r →
        chartMap γ T e₁ e₂ x = chartMap γ T e₁ e₂ x' →
          x.2 = x'.2 ∧ ∃ k : ℤ, x.1 - x'.1 = k * (2 * π) := by
  obtain ⟨r₁, hr₁, hr₁inj⟩ := ThinTube.exists_pos_forall_mem
    (hF.contDiff_thickTube.continuous_fderiv (by simp))
    (fun t v => by simpa using ThinTube.fderiv_add_int_mul hF.thickTube_periodic t 1 v)
    ContinuousLinearMap.isOpen_injective hF.injective_fderiv_thickTube
  have hequiv : ∀ t, ∃ e : (ℝ × (ℂ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      (e : ℝ × (ℂ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)) =
        fderiv ℝ (thickTube γ e₁ e₂) (t, 0) := fun t =>
    ⟨(LinearMap.linearEquivOfInjective (fderiv ℝ (thickTube γ e₁ e₂) (t, 0)).toLinearMap
      (hF.injective_fderiv_thickTube t)
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨r₂, hr₂, hr₂eq⟩ := ThinTube.exists_pos_forall_eq_imp
    (hF.contDiff_thickTube.of_le (by simp)) hF.thickTube_periodic hequiv
    fun s t h => hF.injective s t (by simpa [thickTube, hF.chartBase_zero] using h)
  refine ⟨min (min r₁ r₂) 1, lt_min (lt_min hr₁ hr₂) one_pos, min_le_right _ _, fun x hx => ?_,
    fun x x' hx hx' h => ?_⟩
  · obtain ⟨θ, y, s, z⟩ := x
    simp only at hx
    have hy₁ : ‖((y, 0) : ℂ × ℝ)‖ < r₁ := by
      simpa using hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hd := hF.contDiff_chartMap.differentiable (by simp) (θ, y, s, z)
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b, c, d⟩ h
    have hline : HasDerivAt (fun r : ℝ => ((θ, y, s, z) : ℝ × ℂ × ℝ × ℂ) + r • (a, b, c, d))
        (a, b, c, d) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, b, c, d)).const_add
        ((θ, y, s, z) : ℝ × ℂ × ℝ × ℂ)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [h] at h1
    have hline' : HasDerivAt (fun r : ℝ => ((θ, y, 0) : ℝ × ℂ × ℝ) + r • (a, b, 0))
        (a, b, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, b, (0 : ℝ))).const_add
        ((θ, y, 0) : ℝ × ℂ × ℝ)
    have h1fst : HasDerivAt (fun r : ℝ =>
        thickTube γ e₁ e₂ ((θ, y, 0) + r • ((a, b, 0) : ℝ × ℂ × ℝ))) 0 0 := by
      refine ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt 0 h1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => ?_) |>.congr_deriv (map_zero _)
      simp [thickTube, chartMap]
    have h2 := ((hF.contDiff_thickTube.differentiable (by simp)
      (θ, y, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline' (by simp)).unique h1fst
    have hab : ((a, b, 0) : ℝ × ℂ × ℝ) = 0 := hr₁inj θ (y, 0) hy₁ (by simpa using h2)
    simp only [Prod.mk_eq_zero] at hab
    obtain ⟨rfl, rfl, -⟩ := hab
    obtain ⟨rfl, rfl⟩ := hF.eq_zero_of_hasDerivAt_covector θ s c y z d
      (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt 0 h1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp [chartMap]) |>.congr_deriv (map_zero _))
    rfl
  · obtain ⟨θ, y, s, z⟩ := x
    obtain ⟨θ', y', s', z'⟩ := x'
    simp only at hx hx'
    have hlt : ∀ w : ℂ, ‖w‖ < min (min r₁ r₂) 1 → ‖((w, 0) : ℂ × ℝ)‖ < r₂ := fun w hw => by
      simpa using hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨hy, k, hk⟩ := hr₂eq θ θ' (y, 0) (y', 0) (hlt y hx) (hlt y' hx')
      (by simpa [thickTube, chartMap] using congrArg Prod.fst h)
    simp only [Prod.mk.injEq, and_true] at hy
    subst hy
    have hs : s = s' := exp_injective ((hF.chartMap_mem (θ, y, s, z)).2.symm.trans
      ((congrArg (fun p => ‖p.2‖) h).trans (hF.chartMap_mem (θ', y, s', z')).2))
    subst hs
    have hθ : θ = θ' + k * (2 * π) := by linarith
    subst hθ
    have hV : chartVector γ T e₁ e₂ (θ' + k * (2 * π)) y z = chartVector γ T e₁ e₂ θ' y z := by
      simp only [chartVector, chartBase, normalPoint, stereoVector,
        hF.periodic_curve.int_mul k θ', hF.periodic_tangent.int_mul k θ',
        hF.periodic_normal₁.int_mul k θ', hF.periodic_normal₂.int_mul k θ']
    have h2 := congrArg Prod.snd h
    simp only [chartMap, hV] at h2
    obtain rfl : z' = z :=
      hF.eq_of_chartVector_direction θ' y z z' (smul_right_injective _ (exp_pos s).ne' h2)
    exact ⟨rfl, k, by simp⟩

end IsKnotFrame

/-- Translating `s` is the Liouville flow. -/
theorem chartMap_add_radial (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ × ℂ × ℝ × ℂ)
    (σ : ℝ) :
    chartMap γ T e₁ e₂ (x + (0, 0, σ, 0)) = liouvilleFlow σ (chartMap γ T e₁ e₂ x) := by
  simp [chartMap, liouvilleFlow, exp_add, smul_smul]
  ring_nf

end ConifoldTransition
