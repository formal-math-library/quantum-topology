/-
The kernel of the smoothed intersection number in four-space.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Square
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The kernel

In coordinates `(h, x)` of `ℝ × ℝ³` the kernel is `φ (h) D (|x|²)`.  Here `φ` is even, of integral
one and support in `|h| ≤ δ / 2`, and `x ↦ D (|x|²)` is the divergence of `g (|x|²) x`, a field
that is zero near `0` and is `x / |x|³` for `|x| ≥ δ`.  It is the derivative in `h` of a test
function, so cycles have intersection number zero, and the spatial field turns intersection
numbers into Gauss linking integrals.

## Main definitions

* `Lasagna.GlTwo.kernel δ`: the kernel.
* `Lasagna.GlTwo.index δ A B`: the smoothed intersection number by it, over `4π`.
-/

open scoped BoundedContinuousFunction ContDiff
open Filter Topology

noncomputable section

namespace Lasagna.GlTwo

/-- A smooth step of width `δ` about `0`. -/
def step (δ h : ℝ) : ℝ := Real.smoothTransition (h / δ + 1 / 2)

theorem contDiff_step (δ : ℝ) : ContDiff ℝ ∞ (step δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).add contDiff_const)

theorem step_neg (δ h : ℝ) : step δ (-h) = 1 - step δ h := by
  set x := h / δ + 1 / 2 with hx
  have e : -h / δ + 1 / 2 = 1 - x := by rw [hx]; ring
  have hd := Real.smoothTransition.pos_denom x
  rw [step, step, e, ← hx, Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    eq_sub_iff_add_eq, div_add_div _ _ (by linarith) hd.ne', div_eq_one_iff_eq]
  · ring
  · exact mul_ne_zero (by linarith) hd.ne'

theorem step_of_le {δ h : ℝ} (hδ : 0 < δ) (h' : h ≤ -(δ / 2)) : step δ h = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (by linarith [(div_le_iff₀ hδ).2 (show h ≤ -(1 / 2) * δ by linarith)])

theorem step_of_ge {δ h : ℝ} (hδ : 0 < δ) (h' : δ / 2 ≤ h) : step δ h = 1 :=
  Real.smoothTransition.one_of_one_le
    (by linarith [(le_div_iff₀ hδ).2 (show 1 / 2 * δ ≤ h by linarith)])

theorem deriv_step_eq_zero {δ h : ℝ} (hδ : 0 < δ) (h' : δ / 2 < |h|) : deriv (step δ) h = 0 := by
  rcases lt_abs.1 h' with h' | h'
  · exact (Filter.EventuallyEq.deriv_eq
      ((eventually_gt_nhds h').mono fun x hx => step_of_ge hδ hx.le)).trans (deriv_const h 1)
  · exact (Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds (show h < -(δ / 2) by linarith)).mono
      fun x hx => step_of_le hδ hx.le)).trans (deriv_const h 0)

theorem deriv_step_neg (δ h : ℝ) : deriv (step δ) (-h) = deriv (step δ) h := by
  have := congrArg (fun F => deriv F h) (funext fun x => step_neg δ x)
  simp only [deriv_comp_neg, deriv_const_sub] at this
  linarith

/-- The radial weight: zero near `0`, `u ^ (-3 / 2)` for `u ≥ δ² / 2`. -/
def weight (δ u : ℝ) : ℝ :=
  Real.smoothTransition (4 * u / δ ^ 2 - 1) / (u * Real.sqrt u)

theorem weight_of_le {δ u : ℝ} (hδ : 0 < δ) (h : u ≤ δ ^ 2 / 4) : weight δ u = 0 := by
  rw [weight, Real.smoothTransition.zero_of_nonpos, zero_div]
  linarith [(div_le_one (pow_pos hδ 2)).2 (show 4 * u ≤ δ ^ 2 by linarith)]

theorem weight_of_ge {δ u : ℝ} (hδ : 0 < δ) (h : δ ^ 2 / 2 ≤ u) :
    weight δ u = 1 / (u * Real.sqrt u) := by
  rw [weight, Real.smoothTransition.one_of_one_le]
  linarith [(le_div_iff₀ (pow_pos hδ 2)).2 (show 2 * δ ^ 2 ≤ 4 * u by linarith)]

theorem contDiff_weight {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (weight δ) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u (δ ^ 2 / 4) with h | h
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun x hx => weight_of_le hδ hx.le)
  · have hu : 0 < u := lt_of_lt_of_le (by positivity) h
    exact (Real.smoothTransition.contDiff.contDiffAt.comp u (by fun_prop)).div
      (contDiffAt_id.mul (Real.contDiffAt_sqrt hu.ne')) (by positivity)

/-- The radial factor of the kernel: the divergence of `x ↦ weight (|x|²) x` at `|x|² = u`. -/
def density (δ u : ℝ) : ℝ := 3 * weight δ u + 2 * u * deriv (weight δ) u

theorem contDiff_density {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (density δ) :=
  (contDiff_const.mul (contDiff_weight hδ)).add ((contDiff_const.mul contDiff_id).mul
    (contDiff_infty_iff_deriv.1 (contDiff_weight hδ)).2)

theorem density_eq_zero {δ u : ℝ} (hδ : 0 < δ) (h : δ ^ 2 / 2 < u) : density δ u = 0 := by
  have hu : 0 < u := lt_trans (by positivity) h
  have hd : HasDerivAt (fun x => 1 / (x * Real.sqrt x))
      (-(1 * Real.sqrt u + u * (1 / (2 * Real.sqrt u))) / (u * Real.sqrt u) ^ 2) u := by
    simpa [one_div] using ((hasDerivAt_id u).fun_mul (Real.hasDerivAt_sqrt hu.ne')).fun_inv
      (by positivity)
  rw [density, weight_of_ge hδ h.le,
    Filter.EventuallyEq.deriv_eq ((eventually_gt_nhds h).mono fun x hx => weight_of_ge hδ hx.le),
    hd.deriv]
  have hs : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  field_simp
  rw [hs]
  ring

/-- The square of the length of the spatial part. -/
def spatialSq (z : R4) : ℝ := z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2

theorem contDiff_spatialSq : ContDiff ℝ ∞ spatialSq := by
  have : ∀ i : Fin 4, ContDiff ℝ ∞ fun z : R4 => z i ^ 2 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
  exact ((this 1).add (this 2)).add (this 3)

/-- The kernel as a function. -/
def kernelFun (δ : ℝ) (z : R4) : ℝ := deriv (step δ) (z 0) * density δ (spatialSq z)

theorem contDiff_kernelFun {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (kernelFun δ) :=
  ((contDiff_infty_iff_deriv.1 (contDiff_step δ)).2.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
    ((contDiff_density hδ).comp contDiff_spatialSq)

theorem kernelFun_eq_zero {δ : ℝ} (hδ : 0 < δ) {z : R4} (h : δ ≤ ‖z‖) : kernelFun δ z = 0 := by
  rcases lt_or_ge (δ / 2) |z 0| with h0 | h0
  · simp [kernelFun, deriv_step_eq_zero hδ h0]
  · have hn : ‖z‖ ^ 2 = z 0 ^ 2 + spatialSq z := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, spatialSq]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have h1 : z 0 ^ 2 ≤ δ ^ 2 / 4 := by
      rw [← sq_abs (z 0)]
      nlinarith [abs_nonneg (z 0)]
    have h2 : δ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hδ.le h 2
    rw [kernelFun, density_eq_zero hδ (by nlinarith), mul_zero]

theorem hasCompactSupport_kernelFun {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (kernelFun δ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 δ) fun z hz =>
    kernelFun_eq_zero hδ (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le

theorem kernelFun_neg (δ : ℝ) (z : R4) : kernelFun δ (-z) = kernelFun δ z := by
  simp [kernelFun, spatialSq, deriv_step_neg]

section Test

/-- A bounded version of a continuous function of compact support. -/
def boundedOfCompact {F : R4 → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) : R4 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup F hF
    (hs.exists_bound_of_continuous hF).choose (hs.exists_bound_of_continuous hF).choose_spec

/-- Continuously differentiable functions of compact support are test functions. -/
theorem exists_isTest_boundedOfCompact {F : R4 → ℝ} (hF : ContDiff ℝ 1 F)
    (hs : HasCompactSupport F) :
    ∃ f', IsTest (boundedOfCompact hF.continuous hs) f' := by
  have hc : ∀ i, Continuous fun z => fderiv ℝ F z (axis4 i) := fun i =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ i, HasCompactSupport fun z => fderiv ℝ F z (axis4 i) := fun i =>
    hs.fderiv_apply ℝ (axis4 i)
  refine ⟨fun i => boundedOfCompact (hc i) (hcs i),
    hs.uniformContinuous_of_continuous hF.continuous,
    fun i => (hcs i).uniformContinuous_of_continuous (hc i), fun x => ?_⟩
  have e : fderiv ℝ F x =
      ∑ i, boundedOfCompact (hc i) (hcs i) x • EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v
    have hv : v = ∑ i, v i • axis4 i := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_four, axis4]
    conv_lhs => rw [hv]
    simp [boundedOfCompact, mul_comm]
  exact e ▸ (hF.differentiable one_ne_zero x).hasFDerivAt

/-- Products of test functions are test functions. -/
theorem IsTest.mul {f g : R4 →ᵇ ℝ} {f' g' : Fin 4 → (R4 →ᵇ ℝ)} (hf : IsTest f f')
    (hg : IsTest g g') : IsTest (f * g) fun i => f' i * g + f * g' i := by
  have hu : ∀ {p q : R4 →ᵇ ℝ}, UniformContinuous p → UniformContinuous q →
      UniformContinuous (p * q : R4 →ᵇ ℝ) := by
    intro p q hp hq
    refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
    set M := ‖p‖ + ‖q‖ + 1
    have hM : 0 < M := by positivity
    obtain ⟨a, ha, hpa⟩ := Metric.uniformContinuous_iff.1 hp (ε / (2 * M)) (by positivity)
    obtain ⟨b, hb, hqb⟩ := Metric.uniformContinuous_iff.1 hq (ε / (2 * M)) (by positivity)
    refine ⟨min a b, lt_min ha hb, fun {x y} hxy => ?_⟩
    have h1 : |p x - p y| < ε / (2 * M) := hpa (hxy.trans_le (min_le_left _ _))
    have h2 : |q x - q y| < ε / (2 * M) := hqb (hxy.trans_le (min_le_right _ _))
    have hp' : |p x| ≤ M := (p.norm_coe_le_norm x).trans (by linarith [norm_nonneg q])
    have hq' : |q y| ≤ M := (q.norm_coe_le_norm y).trans (by linarith [norm_nonneg p])
    calc dist ((p * q) x) ((p * q) y) = |p x * (q x - q y) + (p x - p y) * q y| := by
          rw [Real.dist_eq]; congr 1; simp; ring
      _ ≤ |p x| * |q x - q y| + |p x - p y| * |q y| :=
          (abs_add_le _ _).trans (le_of_eq (by rw [abs_mul, abs_mul]))
      _ < M * (ε / (2 * M)) + ε / (2 * M) * M :=
          add_lt_add_of_le_of_lt (mul_le_mul hp' h2.le (abs_nonneg _) hM.le)
            (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hq' (abs_nonneg _))
              (mul_lt_mul_of_pos_right h1 hM))
      _ = ε := by field_simp; ring
  refine ⟨hu hf.uniform hg.uniform,
    fun i => (hu (hf.uniform' i) hg.uniform).add (hu hf.uniform (hg.uniform' i)), fun x => ?_⟩
  have e : f x • (∑ i, g' i x • EuclideanSpace.proj (𝕜 := ℝ) i) +
      g x • (∑ i, f' i x • EuclideanSpace.proj (𝕜 := ℝ) i) =
      ∑ i, (f' i * g + f * g' i) x • EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v
    simp [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact e ▸ (hf.hasFDerivAt x).mul (hg.hasFDerivAt x)

/-- A function of one coordinate. -/
def coordComp (φ : ℝ →ᵇ ℝ) (i : Fin 4) : R4 →ᵇ ℝ :=
  φ.compContinuous ⟨fun z => z i, continuous_coord i⟩

theorem uniformContinuous_coordComp {φ : ℝ →ᵇ ℝ} (hφ : UniformContinuous φ) (i : Fin 4) :
    UniformContinuous (coordComp φ i) :=
  hφ.comp (EuclideanSpace.proj (𝕜 := ℝ) i).uniformContinuous

/-- A function of one coordinate is a test function if the derivative is uniformly continuous. -/
theorem isTest_coordComp {φ φ' : ℝ →ᵇ ℝ} (hu : UniformContinuous φ) (hu' : UniformContinuous φ')
    (hd : ∀ t, HasDerivAt φ (φ' t) t) (i : Fin 4) :
    IsTest (coordComp φ i) fun j => if j = i then coordComp φ' i else 0 where
  uniform := uniformContinuous_coordComp hu i
  uniform' j := by
    by_cases h : j = i
    · simpa [h] using uniformContinuous_coordComp hu' i
    · simpa [h, Pi.zero_def] using
        (uniformContinuous_const : UniformContinuous fun _ : R4 => (0 : ℝ))
  hasFDerivAt x := by
    have e : φ' (x i) • EuclideanSpace.proj (𝕜 := ℝ) i =
        ∑ j, (if j = i then coordComp φ' i else 0) x • EuclideanSpace.proj (𝕜 := ℝ) j := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) fun h => absurd (Finset.mem_univ i) h]
      simp [coordComp]
    exact e ▸ (hd (x i)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

end Test

/-- The kernel, zero unless `δ > 0`. -/
def kernel (δ : ℝ) : R4 →ᵇ ℝ :=
  if hδ : 0 < δ then
    boundedOfCompact (contDiff_kernelFun hδ).continuous (hasCompactSupport_kernelFun hδ)
  else 0

theorem kernel_apply {δ : ℝ} (hδ : 0 < δ) (z : R4) : kernel δ z = kernelFun δ z := by
  rw [kernel, dif_pos hδ]
  rfl

theorem kernel_eq_zero (δ : ℝ) {z : R4} (h : δ ≤ ‖z‖) : kernel δ z = 0 := by
  by_cases hδ : 0 < δ
  · rw [kernel_apply hδ, kernelFun_eq_zero hδ h]
  · simp [kernel, hδ]

theorem exists_isTest_kernel (δ : ℝ) : ∃ f', IsTest (kernel δ) f' := by
  by_cases hδ : 0 < δ
  · rw [kernel, dif_pos hδ]
    exact exists_isTest_boundedOfCompact ((contDiff_kernelFun hδ).of_le (by simp)) _
  · refine ⟨0, ⟨?_, fun _ => uniformContinuous_const, fun x => ?_⟩⟩
    · simpa [kernel, hδ, Pi.zero_def] using
        (uniformContinuous_const : UniformContinuous fun _ : R4 => (0 : ℝ))
    · rw [kernel, dif_neg hδ]
      refine (hasFDerivAt_const (0 : ℝ) x).congr_fderiv ?_
      ext v
      simp

theorem uniformContinuous_kernel (δ : ℝ) : UniformContinuous (kernel δ) :=
  (exists_isTest_kernel δ).choose_spec.uniform

theorem reflect_kernel (δ : ℝ) : reflect (kernel δ) = kernel δ := by
  ext z
  by_cases hδ : 0 < δ
  · rw [reflect_apply, kernel_apply hδ, kernel_apply hδ, kernelFun_neg]
  · simp [kernel, hδ]

theorem pairing_congr {f g : R4 →ᵇ ℝ} (e : f = g) (hf : UniformContinuous f)
    (hg : UniformContinuous g) (A B : Current₂) : pairing hf A B = pairing hg A B := by
  subst e
  rfl

/-- The smoothed intersection number over `4π`. -/
def index (δ : ℝ) (A B : Current₂) : ℝ :=
  pairing (uniformContinuous_kernel δ) A B / (4 * Real.pi)

variable {δ : ℝ} {A A' B B' : Current₂}

theorem index_add_left : index δ (A + A') B = index δ A B + index δ A' B := by
  rw [index, pairing_add_left, add_div, index, index]

theorem index_add_right : index δ A (B + B') = index δ A B + index δ A B' := by
  rw [index, pairing_add_right, add_div, index, index]

/-- Currents on sets further apart than `δ` have index zero. -/
theorem index_eq_zero_of_separated {S T : Set R4} (hA : IsCarried₂ A S) (hB : IsCarried₂ B T)
    (h : ∀ x ∈ S, ∀ y ∈ T, δ ≤ dist x y) : index δ A B = 0 := by
  rw [index, pairing_eq_zero_of_separated _ hA hB fun x hx y hy =>
    kernel_eq_zero δ (by simpa [dist_eq_norm] using h x hx y hy), zero_div]

/-- Two cycles have index zero. -/
theorem index_eq_zero_of_cycles (hA : HasBoundary A 0) (hB : HasBoundary B 0) :
    index δ A B = 0 := by
  by_cases hδ : 0 < δ
  swap
  · have : kernel δ = 0 := by rw [kernel, dif_neg hδ]
    have hz : ∀ L x, conv L (uniformContinuous_kernel δ) x = 0 := fun L x => by
      rw [conv_apply, show shift (kernel δ) x = 0 by rw [this]; rfl, map_zero]
    have hz' : ∀ L, conv L (uniformContinuous_kernel δ) = 0 := fun L =>
      BoundedContinuousFunction.ext (hz L)
    simp [index, pairing, hz']
  let Hb : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (step δ)
    (contDiff_step δ).continuous 1 fun t => by
      rw [Real.norm_eq_abs, step, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  have hd : Continuous (deriv (step δ)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_step δ)).2.continuous
  have hsd : HasCompactSupport (deriv (step δ)) := HasCompactSupport.intro
    (isCompact_Icc (a := -(δ / 2)) (b := δ / 2)) fun t ht =>
      deriv_step_eq_zero hδ (not_le.1 fun h => ht (abs_le.1 h))
  let φb : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (deriv (step δ)) hd
    (hsd.exists_bound_of_continuous hd).choose (hsd.exists_bound_of_continuous hd).choose_spec
  have hdH : ∀ t, HasDerivAt Hb (φb t) t := fun t =>
    ((contDiff_step δ).differentiable (by simp) t).hasDerivAt
  have huH : UniformContinuous Hb := by
    refine Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε / (‖φb‖ + 1), by positivity,
      fun {x y} hxy => ?_⟩
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hdH t).hasDerivWithinAt) (fun t _ => φb.norm_coe_le_norm t) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
    rw [dist_eq_norm]
    refine this.trans_lt ?_
    rw [lt_div_iff₀ (by positivity), dist_eq_norm] at hxy
    nlinarith [norm_nonneg (x - y)]
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (t + 2) - Real.smoothTransition (t - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  -- the spatial factor is cut off in the first coordinate, away from the support of the derivative
  have hD := contDiff_density hδ
  let E : R4 → ℝ := fun z => density δ (spatialSq z)
  have hE : ContDiff ℝ ∞ E := hD.comp contDiff_spatialSq
  obtain ⟨E', hE'⟩ : ∃ E' : Fin 4 → (R4 →ᵇ ℝ), ∃ Eb : R4 →ᵇ ℝ,
      IsTest Eb E' ∧ (∀ z, Eb z = E z) ∧ E' 0 = 0 := by
    let Eh : R4 → ℝ := fun z => χ (z 0) * E z
    have hEh : ContDiff ℝ ∞ Eh :=
      (hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul hE
    have hs : HasCompactSupport Eh := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : R4) (3 + δ)) fun z hz => ?_
      have hn : ‖z‖ ^ 2 = z 0 ^ 2 + spatialSq z := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, spatialSq]
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      have hz' : 3 + δ < ‖z‖ := not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
      have hz2 : (3 + δ) ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ hz' (by positivity) two_ne_zero
      rcases le_or_gt (z 0 ^ 2) 9 with h0 | h0
      · have : density δ (spatialSq z) = 0 := density_eq_zero hδ (by nlinarith)
        simp [Eh, E, this]
      · have : χ (z 0) = 0 := by
          rcases le_or_gt (z 0) 0 with h | h
          · simp only [χ]
            rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),
              Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
          · simp only [χ]
            rw [Real.smoothTransition.one_of_one_le (by linarith),
              Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]
        simp [Eh, this]
    obtain ⟨e', he'⟩ := exists_isTest_boundedOfCompact (hEh.of_le (by simp)) hs
    -- the cut-off is removed by moving to the slice `z₀ = 0`
    let P : R4 →L[ℝ] R4 := ContinuousLinearMap.id ℝ R4 -
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (axis4 0)
    have hP : ∀ z i, P z i = if i = 0 then 0 else z i := fun z i => by
      by_cases h : i = 0 <;> simp [P, axis4, h]
    refine ⟨fun i => if i = 0 then 0 else (e' i).compContinuous ⟨P, P.continuous⟩,
      (boundedOfCompact hEh.continuous hs).compContinuous ⟨P, P.continuous⟩,
      ⟨he'.uniform.comp P.uniformContinuous, fun i => ?_, fun x => ?_⟩, fun z => ?_, if_pos rfl⟩
    · by_cases h : i = 0
      · simpa [h, Pi.zero_def] using
          (uniformContinuous_const : UniformContinuous fun _ : R4 => (0 : ℝ))
      · simpa [h] using (he'.uniform' i).comp P.uniformContinuous
    · have e : (∑ i, e' i (P x) • EuclideanSpace.proj (𝕜 := ℝ) i).comp P =
          ∑ i, (if i = 0 then 0 else (e' i).compContinuous ⟨P, P.continuous⟩) x •
            EuclideanSpace.proj (𝕜 := ℝ) i := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = 0 <;> simp [h, hP]
      exact e ▸ (he'.hasFDerivAt (P x)).comp x P.hasFDerivAt
    · have h1 : χ 0 = 1 := by
        simp only [χ]
        rw [Real.smoothTransition.one_of_one_le (by norm_num),
          Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]
      show χ (P z 0) * E (P z) = E z
      simp [hP, h1, E, spatialSq]
  obtain ⟨Eb, hEb, hEe, hE0⟩ := hE'
  have hQ := (isTest_coordComp huH (hsd.uniformContinuous_of_continuous hd) hdH 0).mul hEb
  have hk : (fun i => (if i = 0 then coordComp φb 0 else 0) * Eb + coordComp Hb 0 * E' i) 0 =
      kernel δ := by
    ext z
    simp [hE0, kernel_apply hδ, kernelFun, coordComp, φb, hEe, E]
  rw [index, ← pairing_congr hk (hQ.uniform' 0), pairing_eq_zero_of_cycles hA hB hQ, zero_div]

/-- The index of a square with a current is symmetric. -/
theorem index_squareCurrent_comm {F : ℝ × ℝ → R4} (hF : ContDiff ℝ 1 F) (B : Current₂) :
    index δ (squareCurrent F) B = index δ B (squareCurrent F) := by
  rw [index, pairing_squareCurrent_comm hF, index]
  rw [pairing_congr (reflect_kernel δ) _ (uniformContinuous_kernel δ)]

end Lasagna.GlTwo

end
