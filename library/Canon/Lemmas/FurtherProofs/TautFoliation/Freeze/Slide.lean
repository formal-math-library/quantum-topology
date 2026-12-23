/-
Small slides in one direction of three-space, and what they do to the kernel of a two-form.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.CommonField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slides

A slide `y + s y • e` moves the points of a space a little in the direction `e`.  Where the slope of
`s` along `e` is `-1` it presses the space together, and the pull-back of a two-form has `e` in its
kernel.  Where the slope lies between `-1` and `0` the kernel of the pull-back lies between `e` and
the old kernel.

## Main definitions

* `FurtherProofs.TautFoliation.dualVector`: the vector that spans the kernel of a two-form on
  three-space;
* `FurtherProofs.TautFoliation.slideDeriv`: the derivative of a slide.

## Main results

* `FurtherProofs.TautFoliation.exists_slide`: slides that press a compact set together.
* `FurtherProofs.TautFoliation.eventually_slide`: small slides keep the kernel in open convex
  cones that contain the direction of the slide.
-/

open Set Filter Topology MeasureTheory
open GaugeAnalysis.ContactExistence (Space3)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation.Slide

/-- A function that is `t` near `0`, is as small as one likes and has slopes between `0` and `1`. -/
theorem exists_abs_le_of_pos {ε : ℝ} (hε : 0 < ε) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ᶠ t in 𝓝 0, θ t = t) ∧ ∀ t, |θ t| ≤ ε ∧ deriv θ t ∈ Icc 0 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hd t : HasDerivAt (fun t => ∫ v in (0 : ℝ)..t, b v) (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable _ _)
      (b.continuous.stronglyMeasurableAtFilter _ _) b.continuous.continuousAt
  have hs : ContDiff ℝ ∞ fun t => ∫ v in (0 : ℝ)..t, b v := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [funext fun t => (hd t).deriv]
    exact b.contDiff
  have hi : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hB t : |∫ v in (0 : ℝ)..t, b v| ≤ ∫ v, ‖b v‖ :=
    (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
      (setIntegral_le_integral hi.norm (.of_forall fun _ => norm_nonneg _))
  have hB0 : 0 ≤ ∫ v, ‖b v‖ := (abs_nonneg _).trans (hB 0)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ε / ((∫ v, ‖b v‖) + 1) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  refine ⟨fun t => κ * ∫ v in (0 : ℝ)..t / κ, b v, contDiff_const.mul (hs.comp (by fun_prop)),
    ?_, fun t => ⟨?_, ?_⟩⟩
  · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |t / κ| < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [h1] with t ht
    rw [intervalIntegral.integral_congr (g := fun _ => 1) fun v hv => b.one_of_mem_closedBall ?_]
    · simp [mul_div_cancel₀ _ hκ0.ne']
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have := abs_sub_left_of_mem_uIcc hv
      rw [sub_zero, sub_zero] at this
      exact this.trans ht.le
  · rw [abs_mul, abs_of_pos hκ0]
    calc κ * |∫ v in (0 : ℝ)..t / κ, b v| ≤ κ * ((∫ v, ‖b v‖) + 1) := by
          have := hB (t / κ)
          gcongr
          linarith
      _ = ε := by rw [hκ]; field_simp
  · have h1 := ((hd (t / κ)).comp t ((hasDerivAt_id t).div_const κ)).const_mul κ
    have h2 : deriv (fun t => κ * ∫ v in (0 : ℝ)..t / κ, b v) t = b (t / κ) :=
      h1.deriv.trans (by field_simp)
    rw [h2]
    exact ⟨b.nonneg, b.le_one⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Slides.**  Let `K` be a compact set on which the height `p` is constant.  There is a small
function with compact support near `K` whose derivative is `-p` near `K` and nearly a multiple
`-κ p` with `0 ≤ κ ≤ 1` elsewhere. -/
theorem exists_slide [FiniteDimensional ℝ E] (p : E →L[ℝ] ℝ) {K O : Set E} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) {a : ℝ} (ha : ∀ y ∈ K, p y = a) :
    ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ ε > 0, ∃ s : E → ℝ, ContDiff ℝ ∞ s ∧ (∀ y ∉ C, s y = 0) ∧
      (∀ y, |s y| < ε ∧ ∃ κ ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ s y + κ • p‖ < ε) ∧
      ∀ᶠ y in 𝓝ˢ K, fderiv ℝ s y = -p := by
  obtain ⟨χ, hχ, hχ1, hχK, C, hC, hCO, hχC⟩ := Manifold.exists_contDiff_eq_one_near hK hO hKO
  refine ⟨C, hC, hCO, fun ε hε => ?_⟩
  have hcs : HasCompactSupport χ := .intro hC hχC
  obtain ⟨B, hB⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨θ, hθ, hθ0, hθ1⟩ := exists_abs_le_of_pos (show 0 < ε / (B + 2) by positivity)
  have hεB : ε / (B + 2) * (B + 2) = ε := div_mul_cancel₀ _ (by positivity)
  have hε0 : 0 < ε / (B + 2) := by positivity
  have hd : ∀ y, HasFDerivAt (fun y => -(χ y * θ (p y - a)))
      (-(χ y • deriv θ (p y - a) • p + θ (p y - a) • fderiv ℝ χ y)) y := fun y => by
    have h1 : HasFDerivAt (fun y => θ (p y - a)) (deriv θ (p y - a) • p) y :=
      ((hθ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y (p.hasFDerivAt.sub_const a)
    exact ((hχ.differentiable (by simp) y).hasFDerivAt.mul h1).neg
  refine ⟨fun y => -(χ y * θ (p y - a)), ((hχ.mul (hθ.comp (p.contDiff.sub contDiff_const))).neg),
    fun y hy => by simp [hχC y hy], fun y => ⟨?_, χ y * deriv θ (p y - a), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [abs_neg, abs_mul, abs_of_nonneg (hχ1 y).1]
    calc χ y * |θ (p y - a)| ≤ 1 * (ε / (B + 2)) :=
          mul_le_mul (hχ1 y).2 (hθ1 _).1 (abs_nonneg _) zero_le_one
      _ < ε := by nlinarith
  · exact mul_nonneg (hχ1 y).1 (hθ1 _).2.1
  · exact mul_le_one₀ (hχ1 y).2 (hθ1 _).2.1 (hθ1 _).2.2
  · rw [(hd y).fderiv, smul_smul, neg_add, add_comm, ← add_assoc, add_neg_cancel, zero_add,
      norm_neg, norm_smul, Real.norm_eq_abs]
    calc |θ (p y - a)| * ‖fderiv ℝ χ y‖ ≤ ε / (B + 2) * B :=
          mul_le_mul (hθ1 _).1 (hB y) (norm_nonneg _) hε0.le
      _ < ε := by nlinarith
  · have h1 : ∀ᶠ y in 𝓝ˢ K, ∀ᶠ z in 𝓝 y, χ z = 1 := eventually_nhdsSet_iff_forall.2 fun y hy =>
      (eventually_nhdsSet_iff_forall.1 hχK y hy).eventually_nhds
    have h2 : ∀ᶠ y in 𝓝ˢ K, ∀ᶠ z in 𝓝 y, θ (p z - a) = p z - a :=
      eventually_nhdsSet_iff_forall.2 fun y hy => by
        have h3 : Tendsto (fun z => p z - a) (𝓝 y) (𝓝 0) := by
          have h : Continuous fun z => p z - a := by fun_prop
          simpa [ha y hy] using h.tendsto y
        exact (h3.eventually hθ0).eventually_nhds
    filter_upwards [h1, h2] with y h1 h2
    have h3 : (fun y => -(χ y * θ (p y - a))) =ᶠ[𝓝 y] fun y => -(p y - a) := by
      filter_upwards [h1, h2] with z h1 h2
      rw [h1, h2, one_mul]
    rw [h3.fderiv_eq]
    exact (p.hasFDerivAt.sub_const a).neg.fderiv

/-- The standard basis of three-space. -/
abbrev unit (i : Fin 3) : Space3 := EuclideanSpace.single i 1

/-- The last coordinate of three-space. -/
abbrev height : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 2

/-- The vector that spans the kernel of a two-form on three-space. -/
def dualVector (Ω : Space3 [⋀^Fin 2]→L[ℝ] ℝ) : Space3 := kernelVector unit Ω

theorem dualVector_zero (Ω : Space3 [⋀^Fin 2]→L[ℝ] ℝ) :
    dualVector Ω 0 = Ω ![unit 1, unit 2] := by simp [dualVector, kernelVector_apply]

theorem dualVector_one (Ω : Space3 [⋀^Fin 2]→L[ℝ] ℝ) :
    dualVector Ω 1 = Ω ![unit 2, unit 0] := by simp [dualVector, kernelVector_apply]

theorem dualVector_two (Ω : Space3 [⋀^Fin 2]→L[ℝ] ℝ) :
    dualVector Ω 2 = Ω ![unit 0, unit 1] := by simp [dualVector, kernelVector_apply]

theorem continuous_dualVector : Continuous dualVector := (kernelVector unit).continuous

/-- A form on a vector and others, by the coordinates of the vector. -/
theorem apply_cons {n : ℕ} (l : Space3 [⋀^Fin (n + 1)]→L[ℝ] ℝ) (v : Space3) (m : Fin n → Space3) :
    l (Matrix.vecCons v m) = v 0 * l (Matrix.vecCons (unit 0) m) +
      v 1 * l (Matrix.vecCons (unit 1) m) + v 2 * l (Matrix.vecCons (unit 2) m) := by
  have h1 (x y : Space3) : l (Matrix.vecCons (x + y) m) =
      l (Matrix.vecCons x m) + l (Matrix.vecCons y m) := l.toAlternatingMap.map_vecCons_add m x y
  have h2 (a : ℝ) (x : Space3) : l (Matrix.vecCons (a • x) m) = a * l (Matrix.vecCons x m) :=
    l.toAlternatingMap.map_vecCons_smul m a x
  have h3 : v = v 0 • unit 0 + v 1 • unit 1 + v 2 • unit 2 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [h3, h1, h1, h2, h2, h2]

/-- A two-form is the triple product with the dual vector. -/
theorem apply_two (Ω : Space3 [⋀^Fin 2]→L[ℝ] ℝ) (v w : Space3) :
    Ω ![v, w] = dualVector Ω 0 * (v 1 * w 2 - v 2 * w 1) +
      dualVector Ω 1 * (v 2 * w 0 - v 0 * w 2) + dualVector Ω 2 * (v 0 * w 1 - v 1 * w 0) := by
  have h0 (v : Space3) : Ω ![v, v] = 0 := by linarith [twoForm_swap Ω v v]
  have h1 (i : Fin 3) : Ω ![unit i, w] = -(w 0 * Ω ![unit 0, unit i] + w 1 * Ω ![unit 1, unit i] +
      w 2 * Ω ![unit 2, unit i]) := by rw [twoForm_swap, apply_cons]
  rw [apply_cons, h1, h1, h1, h0, h0, h0, twoForm_swap Ω (unit 1) (unit 0),
    twoForm_swap Ω (unit 0) (unit 2), twoForm_swap Ω (unit 2) (unit 1), dualVector_zero,
    dualVector_one, dualVector_two]
  ring

/-- A vector in the kernel of a two-form is a multiple of the dual vector. -/
theorem exists_eq_smul_dualVector {Ω : Space3 [⋀^Fin 2]→L[ℝ] ℝ} (h0 : dualVector Ω ≠ 0)
    {v : Space3} (hv : ∀ w, Ω ![v, w] = 0) : ∃ a : ℝ, v = a • dualVector Ω := by
  have h1 := hv (unit 0)
  have h2 := hv (unit 1)
  have h3 := hv (unit 2)
  simp only [apply_two] at h1 h2 h3
  simp at h1 h2 h3
  have h4 : ∀ i j, v j * dualVector Ω i = v i * dualVector Ω j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  obtain ⟨i, hi⟩ : ∃ i, dualVector Ω i ≠ 0 := by
    by_contra! h
    exact h0 (by ext i; simpa using h i)
  refine ⟨v i / dualVector Ω i, ?_⟩
  ext j
  rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, h4]

/-- The derivative of a slide in the vertical direction by a function with derivative `ζ`. -/
def slideDeriv (ζ : Space3 →L[ℝ] ℝ) : Space3 →L[ℝ] Space3 := .id ℝ Space3 + ζ.smulRight (unit 2)

theorem slideDeriv_apply (ζ : Space3 →L[ℝ] ℝ) (v : Space3) :
    slideDeriv ζ v = v + ζ v • unit 2 := rfl

theorem continuous_slideDeriv : Continuous slideDeriv :=
  continuous_const.add ((ContinuousLinearMap.smulRightL ℝ Space3 Space3).flip (unit 2)).continuous

theorem slideDeriv_smul_unit (ζ : Space3 →L[ℝ] ℝ) (k : ℝ) :
    slideDeriv ζ (k • unit 2) = (k * (1 + ζ (unit 2))) • unit 2 := by
  rw [map_smul, mul_smul, add_smul, one_smul]
  rfl

/-- Where a slide is constant on the horizontal planes, the kernel of the pull-back lies between the
vertical direction and the old kernel. -/
theorem dualVector_slide (Ω : Space3 [⋀^Fin 2]→L[ℝ] ℝ) (κ : ℝ) :
    dualVector (Ω.compContinuousLinearMap (slideDeriv (-(κ • height)))) =
      (1 - κ) • dualVector Ω + κ • dualVector Ω 2 • unit 2 := by
  have h (i j : Fin 3) : Ω.compContinuousLinearMap (slideDeriv (-(κ • height))) ![unit i, unit j] =
      Ω ![slideDeriv (-(κ • height)) (unit i), slideDeriv (-(κ • height)) (unit j)] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext k
    fin_cases k <;> rfl
  ext i
  fin_cases i
  · refine (dualVector_zero _).trans ((h 1 2).trans ?_)
    rw [apply_two]
    simp [slideDeriv_apply]
    ring
  · refine (dualVector_one _).trans ((h 2 0).trans ?_)
    rw [apply_two]
    simp [slideDeriv_apply]
    ring
  · refine (dualVector_two _).trans ((h 0 1).trans ?_)
    rw [apply_two]
    simp [slideDeriv_apply]
    ring

/-- The covector at `y` of a one-form with covectors `L` that is moved by a slide with the value `σ`
and the derivative `ζ` at `y`, and corrected by the differential of a function. -/
def slideCovector (L : Space3 → Space3 →L[ℝ] ℝ) (y : Space3) (σ : ℝ) (ζ : Space3 →L[ℝ] ℝ) :
    Space3 →L[ℝ] ℝ :=
  (L (y + σ • unit 2)).comp (slideDeriv ζ) - L (y + σ • unit 2) (unit 2) • ζ -
    σ • (fderiv ℝ (fun z => L z (unit 2)) (y + σ • unit 2)).comp (slideDeriv ζ)

/-- A small slide changes the covectors little, however steep it is. -/
theorem tendsto_slideCovector {L : Space3 → Space3 →L[ℝ] ℝ} {y₀ : Space3} {ζ₀ : Space3 →L[ℝ] ℝ}
    (hL : ContDiffAt ℝ 1 L y₀) {ι : Type*} {F : Filter ι} {y : ι → Space3} {σ : ι → ℝ}
    {ζ : ι → Space3 →L[ℝ] ℝ} (hy : Tendsto y F (𝓝 y₀)) (hσ : Tendsto σ F (𝓝 0))
    (hζ : Tendsto ζ F (𝓝 ζ₀)) : Tendsto (fun q => slideCovector L (y q) (σ q) (ζ q)) F
      (𝓝 (L y₀)) := by
  have h1 : Tendsto (fun q => y q + σ q • unit 2) F (𝓝 y₀) := by
    simpa using hy.add (hσ.smul_const (unit 2))
  have h2 := (continuous_slideDeriv.tendsto _).comp hζ
  have h3 : Continuous fun q : (Space3 →L[ℝ] ℝ) × (Space3 →L[ℝ] Space3) => q.1.comp q.2 :=
    continuous_fst.clm_comp continuous_snd
  have h4 : ContDiffAt ℝ 1 (fun z => L z (unit 2)) y₀ := hL.clm_apply contDiffAt_const
  have h5 := (((h3.tendsto _).comp ((hL.continuousAt.tendsto.comp h1).prodMk_nhds h2)).sub
    ((h4.continuousAt.tendsto.comp h1).smul hζ)).sub (hσ.smul ((h3.tendsto _).comp
      (((h4.fderiv_right (m := 0) le_rfl).continuousAt.tendsto.comp h1).prodMk_nhds h2)))
  have h6 : (L y₀).comp (slideDeriv ζ₀) - L y₀ (unit 2) • ζ₀ -
      (0 : ℝ) • (fderiv ℝ (fun z => L z (unit 2)) y₀).comp (slideDeriv ζ₀) = L y₀ := by
    ext v
    simp [slideDeriv_apply, mul_comm]
  rwa [h6] at h5

/-- Open convex cones over the points of `C` that contain the vertical direction. -/
structure IsConeField (C : Set Space3) (U : Set (Space3 × Space3)) : Prop where
  mem_nhds : ∀ y ∈ C, ∀ v, (y, v) ∈ U → U ∈ 𝓝 (y, v)
  convex : ∀ y, Convex ℝ {v | (y, v) ∈ U}
  smul_mem : ∀ y v (a : ℝ), 0 < a → (y, v) ∈ U → (y, a • v) ∈ U
  unit_mem : ∀ y ∈ C, (y, unit 2) ∈ U

/-- **Small slides keep the kernel in the cones.**  The one-form with covectors `L` is positive on
the vertical direction, and the kernel of the two-form `Ω` lies in the cones.  The same is true
after a small slide whose slope is nearly `-κ` with `κ ∈ [0, 1]`. -/
theorem eventually_slide {T C : Set Space3} {L : Space3 → Space3 →L[ℝ] ℝ}
    {Ω : Space3 → Space3 [⋀^Fin 2]→L[ℝ] ℝ} {U : Set (Space3 × Space3)}
    (hT : IsOpen T) (hC : IsCompact C) (hCT : C ⊆ T) (hL : ∀ y ∈ C, ContDiffAt ℝ 1 L y)
    (hΩ : ∀ y ∈ C, ContinuousAt Ω y) (hU : IsConeField C U) (hLu : ∀ y ∈ C, 0 < L y (unit 2))
    (hΩ2 : ∀ y ∈ C, 0 < L y (dualVector (Ω y)) * dualVector (Ω y) 2)
    (hΩU : ∀ y ∈ C, (y, L y (dualVector (Ω y)) • dualVector (Ω y)) ∈ U) :
    ∀ᶠ q : ℝ × (Space3 →L[ℝ] ℝ) in 𝓝 0, ∀ y ∈ C, ∀ κ ∈ Icc (0 : ℝ) 1, ∀ ζ,
      ζ = q.2 - κ • height → y + q.1 • unit 2 ∈ T ∧ 0 < slideCovector L y q.1 ζ (unit 2) ∧
        ∀ v, v = dualVector ((Ω (y + q.1 • unit 2)).compContinuousLinearMap (slideDeriv ζ)) →
          0 < L y (dualVector (Ω y)) * slideCovector L y q.1 ζ v ∧
            (y, L y (dualVector (Ω y)) • v) ∈ U := by
  have key := (hC.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ × (Space3 →L[ℝ] ℝ))) (K := C ×ˢ Icc (0 : ℝ) 1) (P := fun q r => ∀ ζ,
      ζ = q.2 - r.2 • height → r.1 + q.1 • unit 2 ∈ T ∧ 0 < slideCovector L r.1 q.1 ζ (unit 2) ∧
        ∀ v, v = dualVector ((Ω (r.1 + q.1 • unit 2)).compContinuousLinearMap (slideDeriv ζ)) →
          0 < L r.1 (dualVector (Ω r.1)) * slideCovector L r.1 q.1 ζ v ∧
            (r.1, L r.1 (dualVector (Ω r.1)) • v) ∈ U) ?_
  · filter_upwards [key] with q hq y hy κ hκ using hq (y, κ) ⟨hy, hκ⟩
  rintro ⟨y, κ⟩ ⟨hy, hκ⟩
  have hy : y ∈ C := hy
  have hκ : κ ∈ Icc (0 : ℝ) 1 := hκ
  obtain ⟨F, hF⟩ : ∃ F, F = 𝓝 ((0 : ℝ × (Space3 →L[ℝ] ℝ)), (y, κ)) := ⟨_, rfl⟩
  have h1 : Tendsto (fun q : (ℝ × (Space3 →L[ℝ] ℝ)) × Space3 × ℝ => q.2.1) F (𝓝 y) :=
    hF ▸ (continuous_fst.comp continuous_snd).tendsto _
  have h2 : Tendsto (fun q : (ℝ × (Space3 →L[ℝ] ℝ)) × Space3 × ℝ => q.1.1) F (𝓝 0) :=
    hF ▸ (continuous_fst.comp continuous_fst).tendsto _
  have h3 : Tendsto (fun q : (ℝ × (Space3 →L[ℝ] ℝ)) × Space3 × ℝ => q.1.2 - q.2.2 • height) F
      (𝓝 (-(κ • height))) := by
    have h : Continuous fun q : (ℝ × (Space3 →L[ℝ] ℝ)) × Space3 × ℝ => q.1.2 - q.2.2 • height := by
      fun_prop
    simpa [hF] using h.tendsto ((0 : ℝ × (Space3 →L[ℝ] ℝ)), (y, κ))
  have h4 : Tendsto (fun q : (ℝ × (Space3 →L[ℝ] ℝ)) × Space3 × ℝ => q.2.1 + q.1.1 • unit 2) F
      (𝓝 y) := by simpa using h1.add (h2.smul_const (unit 2))
  -- the one-form and the dual vector after the slide
  have hL1 := tendsto_slideCovector (hL y hy) h1 h2 h3
  have hq1 := (continuous_dualVector.tendsto _).comp
    ((Manifold.contDiff_alternating_compContinuousLinearMap (E := Space3) (E' := Space3) (V := ℝ)
      (k := 2)).continuous.tendsto (Ω y, slideDeriv (-(κ • height))) |>.comp
        (((hΩ y hy).tendsto.comp h4).prodMk_nhds ((continuous_slideDeriv.tendsto _).comp h3)))
  rw [dualVector_slide] at hq1
  have h5 : Continuous fun q : (Space3 →L[ℝ] ℝ) × Space3 => q.1 q.2 :=
    continuous_fst.clm_apply continuous_snd
  have hr1 := (h5.tendsto (L y, dualVector (Ω y))).comp (((hL y hy).continuousAt.tendsto.comp
    h1).prodMk_nhds ((continuous_dualVector.tendsto _).comp ((hΩ y hy).tendsto.comp h1)))
  obtain ⟨r, hr⟩ : ∃ r, r = L y (dualVector (Ω y)) := ⟨_, rfl⟩
  have hr2 := hΩ2 y hy
  rw [← hr] at hr2
  have h6 : 0 < r * L y ((1 - κ) • dualVector (Ω y) + κ • dualVector (Ω y) 2 • unit 2) := by
    have h := hLu y hy
    have h0 : 0 < r ^ 2 := by
      have : r ≠ 0 := fun h => by simp [h] at hr2
      positivity
    simp only [map_add, map_smul, smul_eq_mul, ← hr]
    rcases hκ.2.eq_or_lt with rfl | h'
    · nlinarith [mul_pos hr2 h]
    · nlinarith [mul_nonneg hκ.1 (mul_pos hr2 h).le, mul_pos (sub_pos.2 h') h0]
  have h7 : (y, r • ((1 - κ) • dualVector (Ω y) + κ • dualVector (Ω y) 2 • unit 2)) ∈ U := by
    rw [smul_add, smul_comm r, smul_comm r κ, smul_smul r]
    exact hU.convex y (hr ▸ hΩU y hy) (hU.smul_mem y _ _ hr2 (hU.unit_mem y hy))
      (sub_nonneg.2 hκ.2) hκ.1 (sub_add_cancel _ _)
  rw [← hF]
  filter_upwards [h4.eventually (hT.mem_nhds (hCT hy)), ((h5.tendsto (L y, unit 2)).comp
    (hL1.prodMk_nhds tendsto_const_nhds)).eventually (lt_mem_nhds (hLu y hy)),
    (hr1.mul ((h5.tendsto _).comp (hL1.prodMk_nhds hq1))).eventually (lt_mem_nhds (hr ▸ h6)),
    (h1.prodMk_nhds (hr1.smul hq1)).eventually (hU.mem_nhds y hy _ (hr ▸ h7))]
    with q h1 h2 h3 h4 ζ hζ
  subst hζ
  exact ⟨h1, h2, fun v hv => hv ▸ ⟨h3, h4⟩⟩

end FurtherProofs.TautFoliation.Slide
