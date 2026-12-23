/-
Smooth functions with compact support on the cylinder over an open part of the 3-sphere, and
integration by parts.
-/
import Canon.Lemmas.InstantonFloer.Divergence
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.InstantonFloer.SobolevSections.Closable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration by parts on the cylinder over the 3-sphere

The smooth functions on `ℝ × S³` with compact support in `ℝ × V` and values in the imaginary
quaternions are stable under the derivative in the time, the derivatives along the left-invariant
frame and smooth maps of the values.  The derivatives are antisymmetric for the integral of the
inner product.

## Main results

* `SingularInstanton.frameDeriv_mem_testFunctions`, `SingularInstanton.deriv_mem_testFunctions`:
  the derivatives of these functions.
* `SingularInstanton.pairing_frameDeriv`, `SingularInstanton.pairing_deriv`: integration by parts.
-/

open scoped Quaternion ContDiff RealInnerProductSpace NNReal ENNReal Topology
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton

variable {V : Set ℍ[ℝ]}

/-- The smooth functions on the cylinder over the sphere with compact support in `ℝ × V` and values
in the imaginary quaternions. -/
def testFunctions (V : Set ℍ[ℝ]) : Set (ℝ → ℍ[ℝ] → ℍ[ℝ]) :=
  {φ | ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => φ p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} ∧
    (∀ t x, (φ t x).re = 0) ∧
    ∃ K : Set (ℝ × ℍ[ℝ]), IsCompact K ∧ (∀ p ∈ K, p.2 ∈ V) ∧ ∀ t x, (t, x) ∉ K → φ t x = 0}

/-- A point of the cylinder moved to the sphere along its ray. -/
def radial (p : ℝ × ℍ[ℝ]) : ℝ × ℍ[ℝ] := (p.1, ‖p.2‖⁻¹ • p.2)

theorem contDiffAt_radial {p : ℝ × ℍ[ℝ]} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ radial p :=
  contDiffAt_fst.prodMk ((contDiffAt_inv_norm_smul hp).comp p contDiffAt_snd)

theorem radial_snd_ne_zero {p : ℝ × ℍ[ℝ]} (hp : p.2 ≠ 0) : (radial p).2 ≠ 0 := fun h => by
  have e := norm_inv_norm_smul hp
  rw [show ‖p.2‖⁻¹ • p.2 = 0 from h, norm_zero] at e
  exact zero_ne_one e

theorem isOpen_snd_ne_zero : IsOpen {p : ℝ × ℍ[ℝ] | p.2 ≠ 0} :=
  isOpen_ne_fun continuous_snd continuous_const

/-- A function that vanishes near a point of the cylinder outside a closed set. -/
theorem eventually_eq_zero {φ : ℝ → ℍ[ℝ] → ℍ[ℝ]} {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K)
    (h0 : ∀ t x, (t, x) ∉ K → φ t x = 0) {p : ℝ × ℍ[ℝ]} (hp : p ∉ K) :
    ∀ᶠ q in 𝓝 p, φ q.1 q.2 = 0 :=
  (hK.isClosed.isOpen_compl.eventually_mem hp).mono fun _ hq => h0 _ _ hq

/-- A smooth map of the values over `ℝ × V` carries test functions to test functions. -/
theorem map_mem_testFunctions {F : ℝ → ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]}
    (hF : ∀ {ψ : ℝ × ℍ[ℝ] → ℍ[ℝ]} {p : ℝ × ℍ[ℝ]}, ‖p.2‖⁻¹ • p.2 ∈ V → ContDiffAt ℝ ∞ ψ p →
      ContDiffAt ℝ ∞ (fun q => F q.1 (‖q.2‖⁻¹ • q.2) (ψ q)) p)
    (h0 : ∀ t x, F t x 0 = 0) (hre : ∀ t x y, y.re = 0 → (F t x y).re = 0)
    {φ : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hφ : φ ∈ testFunctions V) :
    (fun t x => F t x (φ t x)) ∈ testFunctions V := by
  obtain ⟨h1, h2, K, hK, hKV, h3⟩ := hφ
  refine ⟨fun p hp => ?_, fun t x => hre t x _ (h2 t x), K, hK, hKV, fun t x hx =>
    (congrArg (F t x) (h3 t x hx)).trans (h0 t x)⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hpK : radial p ∈ K
  · exact hF (hKV _ hpK) ((h1 p hp).contDiffAt (isOpen_snd_ne_zero.mem_nhds hp))
  · have e : (fun q : ℝ × ℍ[ℝ] => F q.1 (‖q.2‖⁻¹ • q.2) (φ q.1 (‖q.2‖⁻¹ • q.2))) =ᶠ[𝓝 p]
        fun _ => 0 :=
      ((contDiffAt_radial hp).continuousAt.eventually (eventually_eq_zero hK h3 hpK)).mono
        fun q hq => by
          show F _ _ (φ (radial q).1 (radial q).2) = 0
          rw [hq, h0]
    exact contDiffAt_const.congr_of_eventuallyEq e

section Derivatives

variable {φ : ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- The derivative of a curve of imaginary quaternions is imaginary. -/
theorem re_deriv_of_re_eq_zero {γ : ℝ → ℍ[ℝ]} (h : ∀ s, (γ s).re = 0) (t : ℝ) :
    (deriv γ t).re = 0 := by
  by_cases hd : DifferentiableAt ℝ γ t
  · have hr : ∀ x : ℍ[ℝ], innerSL ℝ (1 : ℍ[ℝ]) x = x.re := fun x => by
      rw [innerSL_apply_apply, inner_eq_components]
      simp
    have e := ((innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    have e0 : (innerSL ℝ (1 : ℍ[ℝ]) ∘ γ) = fun _ => (0 : ℝ) := funext fun s => (hr _).trans (h s)
    rw [e0, deriv_const, hr] at e
    exact e.symm
  · rw [deriv_zero_of_not_differentiableAt hd, Quaternion.re_zero]

/-- The function of a test function extended along rays. -/
theorem fderiv_radial_fst {φ : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => φ p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0})
    (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    HasDerivAt (fun s => φ s x)
      (fderiv ℝ (fun p : ℝ × ℍ[ℝ] => φ p.1 (‖p.2‖⁻¹ • p.2)) (t, x) (1, 0)) t := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hd := (((h1 (t, x) hx0).contDiffAt (isOpen_snd_ne_zero.mem_nhds hx0)).differentiableAt
    (by simp)).hasFDerivAt
  have e := hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  refine e.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [hx]

theorem fderiv_radial_snd {φ : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => φ p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0})
    (a : Fin 3) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    frameDeriv a (φ t) x =
      fderiv ℝ (fun p : ℝ × ℍ[ℝ] => φ p.1 (‖p.2‖⁻¹ • p.2)) (t, x) (0, x * imUnit a) := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hd := (((h1 (t, x) hx0).contDiffAt (isOpen_snd_ne_zero.mem_nhds hx0)).differentiableAt
    (by simp)).hasFDerivAt
  have e : HasFDerivAt (fun y : ℍ[ℝ] => φ t (‖y‖⁻¹ • y)) _ x :=
    hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [← frameDeriv_radial a (φ t) hx, frameDeriv_eq_of_hasFDerivAt a e]
  simp

/-- The derivative along the frame of a test function is a test function. -/
theorem frameDeriv_mem_testFunctions (a : Fin 3) (hφ : φ ∈ testFunctions V) :
    (fun t => frameDeriv a (φ t)) ∈ testFunctions V := by
  obtain ⟨h1, h2, K, hK, hKV, h3⟩ := hφ
  refine ⟨?_, fun t x => re_deriv_of_re_eq_zero (fun s => h2 t _) 0, K, hK, hKV, fun t x hx => ?_⟩
  · have hf := h1.fderiv_of_isOpen (m := ∞) isOpen_snd_ne_zero (by simp)
    have hr : ContDiffOn ℝ ∞ radial {p : ℝ × ℍ[ℝ] | p.2 ≠ 0} :=
      fun p hp => (contDiffAt_radial hp).contDiffWithinAt
    refine ((hf.comp hr fun _ hp => radial_snd_ne_zero hp).clm_apply
      ((contDiffOn_const (c := (0 : ℝ))).prodMk
        (hr.snd.mul (contDiffOn_const (c := imUnit a))))).congr fun p hp => ?_
    exact fderiv_radial_snd h1 a p.1 (norm_inv_norm_smul hp)
  · have e : φ t =ᶠ[𝓝 x] fun _ => (0 : ℍ[ℝ]) :=
      (Continuous.prodMk_right t).continuousAt.eventually (eventually_eq_zero hK h3 hx)
    exact (frameDeriv_congr_of_eventuallyEq a e).trans (frameDeriv_const a _ x)

/-- The derivative in the time of a test function is a test function. -/
theorem deriv_mem_testFunctions (hφ : φ ∈ testFunctions V) :
    (fun t x => deriv (fun s => φ s x) t) ∈ testFunctions V := by
  obtain ⟨h1, h2, K, hK, hKV, h3⟩ := hφ
  refine ⟨?_, fun t x => re_deriv_of_re_eq_zero (fun s => h2 s x) t, K, hK, hKV, fun t x hx => ?_⟩
  · have hf := h1.fderiv_of_isOpen (m := ∞) isOpen_snd_ne_zero (by simp)
    have hr : ContDiffOn ℝ ∞ radial {p : ℝ × ℍ[ℝ] | p.2 ≠ 0} :=
      fun p hp => (contDiffAt_radial hp).contDiffWithinAt
    refine ((hf.comp hr fun _ hp => radial_snd_ne_zero hp).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℍ[ℝ]))))).congr fun p hp => ?_
    exact (fderiv_radial_fst h1 p.1 (norm_inv_norm_smul hp)).deriv
  · have e : (fun s => φ s x) =ᶠ[𝓝 t] fun _ => (0 : ℍ[ℝ]) :=
      (Continuous.prodMk_left x).continuousAt.eventually (eventually_eq_zero hK h3 hx)
    exact e.deriv_eq.trans (deriv_const t _)

end Derivatives

section Integrals

variable {η ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- The integral of the inner product of two functions on the cylinder. -/
def pairing (η ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]) : ℝ :=
  ∫ p, ⟪η p.1 (toQuaternion p.2), ψ p.1 (toQuaternion p.2)⟫ ∂cylinderMeasure

/-- A test function is measurable and bounded. -/
theorem exists_bound_testFunction (hψ : ψ ∈ testFunctions V) :
    AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ψ p.1 (toQuaternion p.2))
      cylinderMeasure ∧
      ∃ C : ℝ, ∀ᵐ p ∂cylinderMeasure, ‖ψ p.1 (toQuaternion p.2)‖ ≤ C := by
  obtain ⟨h1, h2, K, hK, hKV, h3⟩ := hψ
  have h0 : IsPointwiseNorm fun _ _ _ => 0 := ⟨0, fun _ _ _ => Real.sqrt_zero.symm⟩
  have hS : (fun t => (ψ t, 0) : PairPath) ∈
      SobolevData.testSections ⟨fun _ => V, 0, fun _ _ => le_rfl, _, h0, _, h0⟩ :=
    ⟨h1, fun _ => contDiffOn_const, fun t x => ⟨h2 t x, fun _ => rfl⟩, K, hK, hKV, fun t x hx =>
      ⟨h3 t x hx, fun _ => rfl⟩⟩
  obtain ⟨-, -, -, -, C, hC⟩ := SobolevData.exists_norm_valueAt_le hS
  refine ⟨continuous_fst.comp_aestronglyMeasurable (SobolevData.aestronglyMeasurable_of_test hS),
    C, hC.mono fun p hp => ?_⟩
  have e : ‖valueAt (fun t => (ψ t, 0)) p‖ ≤ C := by
    rwa [← ofReal_norm, ENNReal.ofReal_le_coe] at hp
  exact (norm_fst_le _).trans e

/-- The inner product of two test functions is integrable. -/
theorem integrable_inner_testFunctions (hη : η ∈ testFunctions V) (hψ : ψ ∈ testFunctions V) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ⟪η p.1 (toQuaternion p.2), ψ p.1 (toQuaternion p.2)⟫) cylinderMeasure := by
  obtain ⟨m1, A, hA⟩ := exists_bound_testFunction hη
  obtain ⟨m2, B, hB⟩ := exists_bound_testFunction hψ
  obtain ⟨-, -, K, hK, -, h0⟩ := hψ
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := {p | (p.1, toQuaternion p.2) ∈ K})
    (Measure.integrableOn_of_bounded (M := A * B) (isCompact_preimage hK).measure_ne_top
      (AEStronglyMeasurable.inner (𝕜 := ℝ) m1 m2) (ae_restrict_of_ae ?_)) fun p hp => ?_
  · filter_upwards [hA, hB] with p h1 h2
    exact (norm_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _)
      ((norm_nonneg _).trans h1))
  · rw [h0 _ _ hp, inner_zero_right]

/-- The integral over the cylinder is the integral in the time of the integrals over the sphere. -/
theorem integral_cylinderMeasure {F : ℝ → ℍ[ℝ] → ℝ}
    (hF : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => F p.1 (toQuaternion p.2))
      cylinderMeasure) :
    ∫ p, F p.1 (toQuaternion p.2) ∂cylinderMeasure = ∫ t, sphereIntegral (F t) := by
  rw [cylinderMeasure] at hF ⊢
  rw [integral_prod _ hF]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map _

/-- The slices of a test function are smooth on the sphere. -/
theorem smoothOn_of_mem_testFunctions (hψ : ψ ∈ testFunctions V) (t : ℝ) :
    SmoothOn (ψ t) (sphere 0 1) :=
  hψ.1.comp (contDiff_prodMk_right t).contDiffOn fun x hx h => by
    have e : ‖‖x‖⁻¹ • x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    rw [show x = 0 from h, smul_zero, norm_zero] at e
    exact zero_ne_one e

/-- Integration by parts along the frame. -/
theorem pairing_frameDeriv (a : Fin 3) (hη : η ∈ testFunctions V) (hψ : ψ ∈ testFunctions V) :
    pairing η (fun t => frameDeriv a (ψ t)) = -pairing (fun t => frameDeriv a (η t)) ψ := by
  have hη' := frameDeriv_mem_testFunctions a hη
  have hψ' := frameDeriv_mem_testFunctions a hψ
  have i1 := integrable_inner_testFunctions hη hψ'
  have i2 := integrable_inner_testFunctions hη' hψ
  rw [eq_neg_iff_add_eq_zero, pairing, pairing, ← integral_add i1 i2,
    integral_cylinderMeasure (F := fun t x => ⟪η t x, frameDeriv a (ψ t) x⟫ +
      ⟪frameDeriv a (η t) x, ψ t x⟫) (i1.add i2)]
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
  have hs : SmoothOn (fun x => ⟪η t x, ψ t x⟫) (sphere 0 1) :=
    (smoothOn_of_mem_testFunctions hη t).inner ℝ (smoothOn_of_mem_testFunctions hψ t)
  have e := sphereIntegral_frameDeriv hs a
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) e
  have hp : ‖toQuaternion (p : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)
  have d1 := hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions hη t) a hp 0
  have d2 := hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions hψ t) a hp 0
  have d := (d1.inner ℝ d2).deriv
  simp only [frameCurve_zero] at d
  exact d.symm

/-- The values of a test function at a point of the sphere are smooth with compact support in the
time. -/
theorem contDiff_line (hψ : ψ ∈ testFunctions V) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ContDiff ℝ ∞ (fun t => ψ t x) ∧ ∃ K : Set ℝ, IsCompact K ∧ ∀ t ∉ K, ψ t x = 0 := by
  obtain ⟨h1, -, K, hK, -, h0⟩ := hψ
  refine ⟨?_, Prod.fst '' K, hK.image continuous_fst, fun t ht => h0 t x fun h => ht ⟨_, h, rfl⟩⟩
  have e := h1.comp (s := Set.univ) (contDiff_prodMk_left x).contDiffOn
    fun _ _ h => by simp [show x = 0 from h] at hx
  have e' : (fun t => ψ t x) = (fun p : ℝ × ℍ[ℝ] => ψ p.1 (‖p.2‖⁻¹ • p.2)) ∘ fun t => (t, x) :=
    funext fun t => by simp [hx]
  rw [e']
  exact contDiffOn_univ.1 e

/-- The inner product of two test functions at a point of the sphere is integrable in the time. -/
theorem integrable_inner_line (hη : η ∈ testFunctions V) (hψ : ψ ∈ testFunctions V) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) : Integrable fun t => ⟪η t x, ψ t x⟫ := by
  obtain ⟨h1, K, hK, h0⟩ := contDiff_line hη hx
  exact (h1.continuous.inner (contDiff_line hψ hx).1.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun t ht => by rw [h0 t ht, inner_zero_left])

/-- A function of the cylinder whose integrals in the time vanish has integral zero. -/
theorem integral_cylinderMeasure_eq_zero {F : ℝ → ℍ[ℝ] → ℝ}
    (hF : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => F p.1 (toQuaternion p.2))
      cylinderMeasure) (h0 : ∀ x, ‖x‖ = 1 → ∫ t, F t x = 0) :
    ∫ p, F p.1 (toQuaternion p.2) ∂cylinderMeasure = 0 := by
  rw [cylinderMeasure] at hF ⊢
  rw [integral_prod_symm _ hF,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
  exact (integral_congr_ae (Eventually.of_forall fun p =>
    h0 _ (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)))).trans (integral_zero _ _)

/-- Integration by parts in the time. -/
theorem pairing_deriv (hη : η ∈ testFunctions V) (hψ : ψ ∈ testFunctions V) :
    pairing η (fun t x => deriv (fun s => ψ s x) t) =
      -pairing (fun t x => deriv (fun s => η s x) t) ψ := by
  have hη' := deriv_mem_testFunctions hη
  have hψ' := deriv_mem_testFunctions hψ
  have i1 := integrable_inner_testFunctions hη hψ'
  have i2 := integrable_inner_testFunctions hη' hψ
  rw [eq_neg_iff_add_eq_zero, pairing, pairing, ← integral_add i1 i2]
  refine integral_cylinderMeasure_eq_zero (F := fun t x => ⟪η t x, deriv (fun s => ψ s x) t⟫ +
    ⟪deriv (fun s => η s x) t, ψ t x⟫) (i1.add i2) fun x hx => ?_
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => ((contDiff_line hη hx).1.differentiable (by simp) t).hasDerivAt.inner ℝ
      ((contDiff_line hψ hx).1.differentiable (by simp) t).hasDerivAt)
    ((integrable_inner_line hη hψ' hx).add (integrable_inner_line hη' hψ hx))
    (integrable_inner_line hη hψ hx)

end Integrals

end SingularInstanton
