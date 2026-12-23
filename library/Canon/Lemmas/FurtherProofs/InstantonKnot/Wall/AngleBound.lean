/-
The angles of reducible connections and the derivatives of gauge transformations between them.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Primitives
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Translates

/-!
# The angles of reducible connections

The reducible connections over the product of a sphere and a torus have two angles, up to multiples
of the full angle.  If a gauge transformation almost carries one of them to another one, their
angles are almost equal: along a circle of the torus the transformation has almost a constant rate.

## Main results

* `FurtherProofs.InstantonKnot.enorm_exp_sub_one_mul_eLpNorm_le`: functions with almost constant
  rate along a circle of the torus.
* `FurtherProofs.InstantonKnot.abs_le_of_deriv_eq`: the difference of the angles.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- The derivative along a circle of the torus. -/
private theorem hasDerivAt_wallShift (r : ℝ) (i : Fin 2)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℂ}
    (hf : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ f)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (wallShift (s • EuclideanSpace.single i 1) x))
      ((√π / exp r : ℝ) * frameDeriv (wallMetric r).frame (Fin.natAdd 2 i) f
        (wallShift (t • EuclideanSpace.single i 1) x)) t := by
  obtain ⟨y, hy⟩ := proj_surjective x.2
  let g : FlatTorus 2 → ℂ := fun q => f (x.1, q)
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g := hf.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : ContDiff ℝ ∞ (g ∘ proj) := (hg.comp (contMDiff_proj ∞)).contDiff
  have h2 : HasDerivAt (fun s : ℝ => y + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
  have h3 := ((h1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h2
  have h4 (s : ℝ) : proj (y + s • EuclideanSpace.single i (1 : ℝ)) =
      (wallShift (s • EuclideanSpace.single i 1) x).2 := by
    rw [proj_add, hy]
    rfl
  have h5 : frameDeriv (wallMetric r).frame (Fin.natAdd 2 i) f
      (wallShift (t • EuclideanSpace.single i 1) x) = (exp r : ℂ) *
        ((√π)⁻¹ • fderiv ℝ (g ∘ proj) (y + t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1)) := by
    rw [← frameDeriv_squareTorus, h4, frameDeriv_wallMetric]
    refine congrArg₂ (· * ·) (by fin_cases i <;> rfl) ?_
    exact frameDeriv_productFrame_natAdd (e := roundSphere.frame) (e' := squareTorus.frame)
      ((hf _).mdifferentiableAt (by simp)) i
  have h6 : (fun s : ℝ => f (wallShift (s • EuclideanSpace.single i 1) x)) =
      (g ∘ proj) ∘ fun s => y + s • EuclideanSpace.single i (1 : ℝ) :=
    funext fun s => congrArg (fun q => f (x.1, q)) (h4 s).symm
  have h7 : (√π : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 pi_pos).ne'
  have h8 : (exp r : ℂ) ≠ 0 := by exact_mod_cast (exp_pos r).ne'
  rw [h5, h6]
  refine h3.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  field_simp

/-- The values of a function along a circle of the torus. -/
private theorem contDiff_wallShift (i : Fin 2)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℂ}
    (hf : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ f)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ContDiff ℝ ∞ fun s : ℝ => f (wallShift (s • EuclideanSpace.single i 1) x) := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => s • EuclideanSpace.single i (1 : ℝ) :=
    contDiff_id.smul contDiff_const
  exact (hf.comp (contMDiff_const.prodMk (contMDiff_add_proj.comp
    (h1.contMDiff.prodMk contMDiff_const)))).contDiff

/-- **Functions with almost constant rate along a circle** of the torus are small, or the rate is
almost a multiple of the full angle. -/
theorem enorm_exp_sub_one_mul_eLpNorm_le (r : ℝ) (i : Fin 2) (c : ℝ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℂ}
    (hf : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ f)
    {h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℂ}
    (hh : StronglyMeasurable h) (hfh : ∀ x, (√π / exp r : ℝ) *
      frameDeriv (wallMetric r).frame (Fin.natAdd 2 i) f x = c * Complex.I * f x + h x) :
    ‖Complex.exp (-(c * Complex.I)) - 1‖ₑ * eLpNorm f 1 (wallMetric r).volume ≤
      eLpNorm h 1 (wallMetric r).volume := by
  let τ (t : ℝ) : EuclideanSpace ℝ (Fin 2) := t • EuclideanSpace.single i 1
  have h1 (x) : (Complex.exp (-(c * Complex.I)) - 1) * f x =
      ∫ t in (0 : ℝ)..1, Complex.exp (-(t * c * Complex.I)) * h (wallShift (τ t) x) := by
    have h2 (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (-(s * c * Complex.I)) *
        f (wallShift (τ s) x)) (Complex.exp (-(t * c * Complex.I)) * h (wallShift (τ t) x)) t := by
      have h3 : HasDerivAt (fun s : ℝ => -((s : ℂ) * c * Complex.I)) (-(c * Complex.I)) t := by
        simpa [mul_assoc] using ((hasDerivAt_id t).ofReal_comp.mul_const (c * Complex.I)).fun_neg
      refine (h3.cexp.mul (hasDerivAt_wallShift r i hf x t)).congr_deriv ?_
      rw [hfh]
      ring
    have h4 : Continuous fun t : ℝ => Complex.exp (-(t * c * Complex.I)) *
        h (wallShift (τ t) x) := by
      have h5 : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (-(s * c * Complex.I)) *
          f (wallShift (τ s) x) :=
        (((Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const).neg.cexp).mul
          (contDiff_wallShift i hf x)
      exact (h5.continuous_deriv (by simp)).congr fun t => (h2 t).deriv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
      (h4.intervalIntegrable 0 1)]
    have h5 : wallShift (τ 1) x = x := by
      refine Prod.ext rfl ?_
      have h6 : proj (τ 1) = 0 := by
        rw [← proj_zero]
        exact proj_eq_proj_iff.2 fun j =>
          ⟨if j = i then -1 else 0, by by_cases h : j = i <;> simp [τ, h]⟩
      exact (congrArg (x.2 + ·) h6).trans (add_zero _)
    have h6 : wallShift (τ 0) x = x := by
      refine Prod.ext rfl ?_
      have h6 : proj (τ 0) = 0 := (congrArg proj (zero_smul ℝ _)).trans proj_zero
      exact (congrArg (x.2 + ·) h6).trans (add_zero _)
    rw [h5, h6]
    simp
    ring
  have h2 : Continuous fun z : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) × ℝ =>
      wallShift (τ z.2) z.1 :=
    continuous_fst.fst.prodMk (continuous_fst.snd.add
      (continuous_proj.comp (continuous_snd.smul continuous_const)))
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
    ← lintegral_const_mul' _ _ enorm_ne_top]
  calc ∫⁻ x, ‖Complex.exp (-(c * Complex.I)) - 1‖ₑ * ‖f x‖ₑ ∂(wallMetric r).volume
    _ ≤ ∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ‖h (wallShift (τ t) x)‖ₑ) ∂(wallMetric r).volume := by
      refine lintegral_mono fun x => ?_
      rw [← enorm_mul, h1, intervalIntegral.integral_of_le zero_le_one]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun t => ?_)
      have h3 : ‖Complex.exp (-(t * c * Complex.I))‖ₑ = 1 := by
        rw [← ofReal_norm, ← neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
      rw [enorm_mul, h3, one_mul]
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ‖h (wallShift (τ t) x)‖ₑ ∂(wallMetric r).volume :=
      lintegral_lintegral_swap (hh.measurable.comp h2.measurable).enorm.aemeasurable
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ‖h x‖ₑ ∂(wallMetric r).volume :=
      lintegral_congr fun t => (measurePreserving_wallShift r (τ t)).lintegral_comp
        hh.measurable.enorm
    _ = ∫⁻ x, ‖h x‖ₑ ∂(wallMetric r).volume := by simp

/-- The complex number `z` of the quaternion `z + w j`. -/
def partOne : ℍ[ℝ] →ₗ[ℝ] ℂ where
  toFun p := ⟨p.re, p.imI⟩
  map_add' p q := by apply Complex.ext <;> simp
  map_smul' r p := by apply Complex.ext <;> simp

/-- The two parts are orthogonal. -/
theorem norm_sq_partOne_add (p : ℍ[ℝ]) : ‖partOne p‖ ^ 2 + ‖partJ p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [partOne, partJ, LinearMap.coe_mk, AddHom.coe_mk]
  ring

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (L : LineBundle T)

/-- The complex parts of sections are functions. -/
theorem LineBundle.isParallel_partOne : IsParallel L.toQuaternionBundle.toMetricBundle
    (MetricBundle.trivial T ℂ) partOne where
  turn _ _ := rfl
  form {k x} _ i p := by
    show (0 : ℂ) = partOne (L.rate k i x • timesJ (Complex.I * partJ p))
    have h : partOne (timesJ (Complex.I * partJ p)) = 0 := rfl
    rw [map_smul, h, smul_zero]

end

/-- The size of rotations by at most half of the full angle. -/
private theorem mul_abs_le_norm_exp_sub_one {c : ℝ} (hc : |c| ≤ π) :
    2 / π * |c| ≤ ‖Complex.exp (-(c * Complex.I)) - 1‖ := by
  have h1 : -((c : ℂ) * Complex.I) = Complex.I * ((-c : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 := mul_abs_le_abs_sin (x := c / 2) (by rw [abs_div, abs_two]; linarith)
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    neg_div, sin_neg, abs_neg, abs_two]
  rw [abs_div, abs_two] at h2
  linarith

/-- The products with the harmonic forms. -/
private theorem mul_wallForm_add (θ : ℝ × ℝ) (p : ℍ[ℝ])
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (i : Fin 4) :
    partOne (p * wallForm θ x i + wallForm θ x i * p) =
      2 * ((![0, 0, θ.1, θ.2] : Fin 4 → ℝ) i : ℂ) * Complex.I * partOne p ∧
    partJ (p * wallForm θ x i + wallForm θ x i * p) = 0 := by
  rw [wallForm_apply, mul_smul_comm, smul_mul_assoc, ← smul_add, map_smul, map_smul]
  have h1 : partOne (p * ((Complex.I : ℂ) : ℍ[ℝ]) + ((Complex.I : ℂ) : ℍ[ℝ]) * p) =
      2 * (Complex.I * partOne p) := by
    apply Complex.ext <;> simp [partOne] <;> ring
  have h2 : partJ (p * ((Complex.I : ℂ) : ℍ[ℝ]) + ((Complex.I : ℂ) : ℍ[ℝ]) * p) = 0 := by
    apply Complex.ext <;> simp [partJ]
  rw [h1, h2, Complex.real_smul, smul_zero]
  exact ⟨by ring, rfl⟩

section

variable {r : ℝ} {θ : ℝ × ℝ} {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
  (hv : v ∈ (wallLine r).toQuaternionBundle.gaugeGroup)
  {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
  (hg2 : MemLp g 2 (wallMetric r).volume)
  (h : ∀ x i, (wallLine r).toQuaternionBundle.deriv i v x =
    v x * wallForm θ x i + wallForm θ x i * v x + g x i)
include hv hg2 h

/-- The part in the line bundle is small. -/
private theorem two_mul_integral_partJ_le : 2 * ∫ x, ‖partJ (v x)‖ ^ 2 ∂(wallMetric r).volume ≤
    ∫ x, ‖g x‖ ^ 2 ∂(wallMetric r).volume := by
  have hβ := (wallLine r).isParallel_partJ.isSmooth hv.1
  refine ((hasConstantCurvature_wallLine r).integral_le_gradient (isSurfaceTimesPlane_wallMetric r)
    hβ (.of_compactSpace _)).trans (integral_mono
      ((hβ.memLp_gradient (.of_compactSpace _) 2).integrable_norm_pow two_ne_zero)
      (hg2.integrable_norm_pow two_ne_zero) fun x => ?_)
  show ‖_‖ ^ 2 ≤ ‖_‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (wallLine r).toMetricBundle.deriv i (fun x => partJ (v x)) x = partJ (g x i) := by
    rw [(wallLine r).isParallel_partJ.deriv (hv.1.isDiffAt x), h, map_add,
      (mul_wallForm_add _ _ _ _).2, zero_add]
  rw [MetricBundle.gradient_apply, h1]
  nlinarith [norm_sq_partOne_add (g x i), sq_nonneg ‖partOne (g x i)‖]

/-- The complex part has almost a constant rate. -/
private theorem norm_exp_mul_integral_partOne_le (hg : StronglyMeasurable g) (i : Fin 2) {c : ℝ}
    (hc : c = 2 * (√π / exp r) * (![0, 0, θ.1, θ.2] : Fin 4 → ℝ) (Fin.natAdd 2 i)) :
    ‖Complex.exp (-(c * Complex.I)) - 1‖ * ∫ x, ‖partOne (v x)‖ ∂(wallMetric r).volume ≤
      √π / exp r * ∫ x, ‖g x‖ ∂(wallMetric r).volume := by
  have hf : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ fun x => partOne (v x) :=
    MetricBundle.isSmooth_trivial.1 ((wallLine r).isParallel_partOne.isSmooth hv.1)
  let k (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : ℂ :=
    (√π / exp r : ℝ) * partOne (g x (Fin.natAdd 2 i))
  have hk0 : Continuous fun p : FormSpace => partOne (p (Fin.natAdd 2 i)) :=
    partOne.toContinuousLinearMap.continuous.comp (PiLp.continuous_apply 2 _ _)
  have hk : StronglyMeasurable k :=
    stronglyMeasurable_const.mul (hk0.comp_stronglyMeasurable hg)
  have h1 := enorm_exp_sub_one_mul_eLpNorm_le r i c hf hk (fun x => by
    have h2 := (wallLine r).isParallel_partOne.deriv (hv.1.isDiffAt x) (Fin.natAdd 2 i)
    rw [MetricBundle.deriv_trivial, h, map_add, (mul_wallForm_add _ _ _ _).1] at h2
    rw [h2, hc]
    simp only [k]
    push_cast
    ring)
  have hg1 := hg2.integrable one_le_two
  have h3 (x) : ‖k x‖ ≤ √π / exp r * ‖g x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (PiLp.norm_apply_le (g x) (Fin.natAdd 2 i))
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    nlinarith [norm_sq_partOne_add (g x (Fin.natAdd 2 i)), sq_nonneg ‖partJ (g x (Fin.natAdd 2 i))‖]
  have hk1 : Integrable k (wallMetric r).volume :=
    (hg1.norm.const_mul (√π / exp r)).mono' hk.aestronglyMeasurable (.of_forall h3)
  have hf1 : Integrable (fun x => partOne (v x)) (wallMetric r).volume :=
    hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm] at h1
  have h4 := ENNReal.toReal_mono hk1.2.ne h1
  rw [ENNReal.toReal_mul, toReal_enorm, ← integral_norm_eq_lintegral_enorm hf1.1,
    ← integral_norm_eq_lintegral_enorm hk1.1] at h4
  refine h4.trans ?_
  rw [← integral_const_mul]
  exact integral_mono hk1.norm (hg1.norm.const_mul _) h3

end

/-- The integral of a norm. -/
private theorem integral_norm_le {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] {g : X → V} (hg : MemLp g 2 μ) :
    ∫ x, ‖g x‖ ∂μ ≤ √(μ.real univ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (μ := μ)
    (f := fun _ => (1 : ℝ)) (g := fun x => ‖g x‖) (ae_of_all μ fun _ => zero_le_one)
    (ae_of_all μ fun x => norm_nonneg _) (memLp_const 1) (by simpa using hg.norm)
  simpa [Real.sqrt_eq_rpow] using h

/-- The estimates give a bound. -/
private theorem le_sqrt_of_bounds {a b x y P G N : ℝ} (ha : 1 ≤ a) (hb : b ≤ 1) (hb0 : 0 ≤ b)
    (hx : |x| ≤ 1 / 2) (hxy : 4 * |x| ≤ y) (hP : a ^ 2 - N / 2 ≤ P) (hG : G ≤ a * √N)
    (h : y * P ≤ a * b * G) : |x| ≤ √N := by
  obtain hN | hN := le_total (a ^ 2) N
  · have h1 : 1 ≤ √N := one_le_sqrt.2 (by nlinarith)
    linarith
  · have h1 : 4 * |x| * (a ^ 2 / 2) ≤ y * P :=
      mul_le_mul hxy (by linarith) (by positivity)
        ((mul_nonneg (by norm_num) (abs_nonneg x)).trans hxy)
    have h2 : a * b * G ≤ a * 1 * (a * √N) := by
      refine (mul_le_mul_of_nonneg_left hG (by positivity)).trans ?_
      gcongr
    have h3 : a ^ 2 * (2 * |x|) ≤ a ^ 2 * √N := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 (by positivity)
    linarith [abs_nonneg x]

/-- **The difference of the angles of two reducible connections** is bounded by the size of the
derivative of a gauge transformation between them. -/
theorem abs_le_of_deriv_eq {r : ℝ} (hr : r ≤ 1) {ρ : EuclideanSpace ℝ (Fin 2)}
    (hρ : ∀ i, |ρ i| ≤ 1 / 2) {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hv : v ∈ (wallLine r).toQuaternionBundle.gaugeGroup)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hg : StronglyMeasurable g) (hg2 : MemLp g 2 (wallMetric r).volume)
    (h : ∀ x i, (wallLine r).toQuaternionBundle.deriv i v x =
      v x * wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x i +
        wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x i * v x + g x i) (i : Fin 2) :
    |ρ i| ≤ √(∫ x, ‖g x‖ ^ 2 ∂(wallMetric r).volume) := by
  set N := ∫ x, ‖g x‖ ^ 2 ∂(wallMetric r).volume
  have hv1 : MemLp v 2 (wallMetric r).volume := hv.1.memLp 2 (.of_compactSpace _)
  -- the complex part is not small
  have h1 : (π / exp r) ^ 2 - N / 2 ≤ ∫ x, ‖partOne (v x)‖ ∂(wallMetric r).volume := by
    have hf : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ fun x => partOne (v x) :=
      MetricBundle.isSmooth_trivial.1 ((wallLine r).isParallel_partOne.isSmooth hv.1)
    have hβ : Integrable (fun x => ‖partJ (v x)‖ ^ 2) (wallMetric r).volume :=
      (((wallLine r).isParallel_partJ.isSmooth hv.1).memLp 2
        (.of_compactSpace _)).integrable_norm_pow two_ne_zero
    have h1 := two_mul_integral_partJ_le hv hg2 h
    have h2 : ∫ x, (1 - ‖partJ (v x)‖ ^ 2) ∂(wallMetric r).volume ≤
        ∫ x, ‖partOne (v x)‖ ∂(wallMetric r).volume := by
      refine integral_mono ((integrable_const 1).sub hβ)
        (hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).norm fun x => ?_
      have h3 := norm_sq_partOne_add (v x)
      rw [hv.2] at h3
      show 1 - ‖partJ (v x)‖ ^ 2 ≤ ‖partOne (v x)‖
      nlinarith [norm_nonneg (partOne (v x)), sq_nonneg ‖partJ (v x)‖]
    rw [integral_sub (integrable_const 1) hβ, integral_const, smul_eq_mul, mul_one,
      volume_wallMetric] at h2
    linarith
  have h2 : ∫ x, ‖g x‖ ∂(wallMetric r).volume ≤ π / exp r * √N := by
    have h2 := integral_norm_le hg2
    rwa [volume_wallMetric, sqrt_sq (by positivity)] at h2
  have h3 : ∃ c : ℝ, |c| = 2 * π * |ρ i| ∧ ‖Complex.exp (-(c * Complex.I)) - 1‖ *
      ∫ x, ‖partOne (v x)‖ ∂(wallMetric r).volume ≤
        √π / exp r * ∫ x, ‖g x‖ ∂(wallMetric r).volume := by
    refine ⟨_, ?_, norm_exp_mul_integral_partOne_le hv hg2 h hg (1 - i) rfl⟩
    have h4 (t : ℝ) : 2 * (√π / exp r) * (exp r * √π * t) = 2 * π * t := by
      have h5 := mul_self_sqrt pi_pos.le
      field_simp
      linear_combination t * h5
    have h5 (t : ℝ) : |2 * π * t| = 2 * π * |t| := by
      rw [abs_mul, abs_of_pos two_pi_pos]
    fin_cases i
    · exact (congrArg abs ((congrArg _ (neg_mul_eq_mul_neg _ _)).trans (h4 _))).trans
        ((h5 _).trans (by rw [abs_neg]; rfl))
    · exact (congrArg abs (h4 _)).trans (h5 _)
  obtain ⟨c, hc, h4⟩ := h3
  have h5 := mul_abs_le_norm_exp_sub_one (c := c) (by rw [hc]; nlinarith [hρ i, pi_pos])
  have h6 : 2 / π * |c| = 4 * |ρ i| := by
    rw [hc]
    field_simp
    ring
  have h7 : √π / exp r = π / exp r * (√π)⁻¹ := by
    have h8 := mul_self_sqrt pi_pos.le
    field_simp
    linarith
  have h8 : 1 ≤ π / exp r := by
    rw [le_div_iff₀ (exp_pos r), one_mul]
    linarith [exp_le_exp.2 hr, exp_one_lt_d9, pi_gt_three]
  have h9 : (√π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [pi_gt_three]))
  rw [h6] at h5
  rw [h7] at h4
  exact le_sqrt_of_bounds h8 h9 (by positivity) (hρ i) h5 h1 h2 h4

end FurtherProofs.InstantonKnot
