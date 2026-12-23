/-
The difference of the charges of two connections as the degree of a quaternionic function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Puncture

/-!
# The charge and functions with zeros

Let `v` be a function to the quaternions with compact zero set, and let the transform of the
connection `A` by `v / |v|` be near the connection `B` at infinity.  The difference of the charges
is the degree of `v` at its zeros: the integral of the pull-back of a form on the quaternions with
support in a shell around zero.

## Main results

* `FurtherProofs.PropertyP.gaugeTransform_normalize`: the logarithmic derivative of `v / |v|`.
* `FurtherProofs.PropertyP.charge_sub_charge_eq_integral_det`: the difference of the charges.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- The standard basis of the quaternions. -/
def quaternionBasis : Basis (Fin 4) ℝ ℍ[ℝ] := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)

/-- The coordinates in the standard basis. -/
theorem coe_quaternionBasis_repr (p : ℍ[ℝ]) :
    ⇑(quaternionBasis.repr p) = ![p.re, p.imI, p.imJ, p.imK] :=
  QuaternionAlgebra.coe_basisOneIJK_repr (-1) 0 (-1) p

/-- The determinant of the products with a quaternion. -/
theorem det_quaternionBasis_mul (p : ℍ[ℝ]) (w : Fin 4 → ℍ[ℝ]) :
    quaternionBasis.det (fun l => p * w l) = ‖p‖ ^ 4 * quaternionBasis.det w := by
  have h1 : LinearMap.det (LinearMap.mulLeft ℝ p) = ‖p‖ ^ 4 := by
    rw [← LinearMap.det_toMatrix quaternionBasis]
    have h2 : LinearMap.toMatrix quaternionBasis quaternionBasis (LinearMap.mulLeft ℝ p) =
        !![p.re, -p.imI, -p.imJ, -p.imK; p.imI, p.re, -p.imK, p.imJ;
          p.imJ, p.imK, p.re, -p.imI; p.imK, -p.imJ, p.imI, p.re] := by
      ext i j
      have h3 := coe_quaternionBasis_repr (quaternionBasis j)
      rw [LinearMap.toMatrix_apply, coe_quaternionBasis_repr, LinearMap.mulLeft_apply]
      rw [Basis.repr_self] at h3
      have c := fun k => congrFun h3 k
      have c0 := c 0
      have c1 := c 1
      have c2 := c 2
      have c3 := c 3
      fin_cases j <;> simp at c0 c1 c2 c3 <;> fin_cases i <;> simp [← c0, ← c1, ← c2, ← c3]
    rw [h2, show ‖p‖ ^ 4 = (‖p‖ * ‖p‖) ^ 2 by ring, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [← h1, ← Basis.det_comp]
  rfl

/-- The determinant of four quaternions is continuous. -/
theorem continuous_det_quaternionBasis :
    Continuous fun w : Fin 4 → ℍ[ℝ] => quaternionBasis.det w := by
  simp only [Basis.det_apply]
  exact Continuous.matrix_det (continuous_matrix fun i l =>
    (LinearMap.continuous_of_finiteDimensional (quaternionBasis.coord i)).comp (continuous_apply l))

/-- The three-form `⟨b ∧ b ∧ b⟩` of the imaginary parts and the one-form of the real parts. -/
theorem sum_re_mul_wedgeField_im (w : Fin 4 → ℍ[ℝ]) :
    ∑ l, (w l).re * wedgeField (fun i => (w i).im) (fun i j => ⁅(w i).im, (w j).im⁆) l =
      -6 * quaternionBasis.det w := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℍ[ℝ], ∀ i, (b i).re = 0 ∧ (b i).imI = ![1, 0, 0] i ∧
      (b i).imJ = ![0, 1, 0] i ∧ (b i).imK = ![0, 0, 1] i :=
    ⟨fun i => ⟨0, _, _, _⟩, fun i => ⟨rfl, rfl, rfl, rfl⟩⟩
  have h := sum_mul_wedgeField (quaternionBasis.toMatrix w) fun i => (hb i).1
  have h1 : ∀ l, ∑ i : Fin 3, quaternionBasis.toMatrix w i.succ l • b i = (w l).im := fun l => by
    simp only [Basis.toMatrix_apply, coe_quaternionBasis_repr, Fin.sum_univ_three]
    ext <;> simp [hb]
  have h2 : inner ℝ (b 0) (b 1 * b 2) = 1 := by
    rw [Quaternion.inner_def]
    simp [hb]
  have h3 : ∀ l, quaternionBasis.toMatrix w 0 l = (w l).re := fun l => by
    rw [Basis.toMatrix_apply, coe_quaternionBasis_repr]
    rfl
  simpa only [h1, h2, h3, mul_one, Basis.det_apply] using h

/-- A continuous function which is in `L^p` outside a compact set is in `L^p`. -/
theorem memLp_of_compl {X V : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup V] [SecondCountableTopologyEither X V] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f g : X → V} (hf : Continuous f) {L : Set X} (hL : IsCompact L)
    (hfg : ∀ x ∉ L, f x = g x) {p : ℝ≥0∞} (hg : MemLp g p (μ.restrict Lᶜ)) : MemLp f p μ := by
  have hm := hL.measurableSet
  have : IsFiniteMeasure (μ.restrict L) := ⟨by simpa using hL.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hf.continuousOn
  have h1 : MemLp f p (μ.restrict L) := MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hm hC)
  have h2 : MemLp f p (μ.restrict Lᶜ) := (memLp_congr_ae
    (ae_restrict_of_forall_mem hm.compl hfg)).2 hg
  rw [← indicator_self_add_compl L f]
  exact ((memLp_indicator_iff_restrict hm).2 h1).add ((memLp_indicator_iff_restrict hm.compl).2 h2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {v : M → ℍ[ℝ]} {x : M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The chain rule. -/
theorem frameDeriv_comp_left {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : ℍ[ℝ] → W}
    (hφ : DifferentiableAt ℝ φ (v x)) (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v x) (l : Fin 4) :
    frameDeriv e l (fun y => φ (v y)) x = fderiv ℝ φ (v x) (frameDeriv e l v x) := by
  have h := mfderiv_comp x hφ.mdifferentiableAt hv
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h (e l x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Normalised functions are smooth away from the zeros. -/
theorem contMDiffOn_normalize (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) :
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => ‖v y‖⁻¹ • v y) {y | v y ≠ 0} :=
  ContMDiffOn.smul (fun y hy => (((contDiffAt_norm ℝ hy).contMDiffAt.comp y (hv y)).inv₀
    (norm_ne_zero_iff.2 hy)).contMDiffWithinAt) hv.contMDiffOn

/-- The logarithmic derivatives of a normalised function. -/
theorem gaugeTransform_normalize (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hx : v x ≠ 0) (l : Fin 4) :
    gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) 0 l x = ((v x)⁻¹ * frameDeriv e l v x).im := by
  set u : M → ℍ[ℝ] := fun y => ‖v y‖⁻¹ • v y with hu
  have hO : IsOpen {y | v y ≠ 0} := isOpen_ne.preimage hv.continuous
  have hus : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u {y | v y ≠ 0} := contMDiffOn_normalize hv
  have hx' : ‖v x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hre := re_gaugeTransform_of_contMDiffOn (e := e) (A := 0) hO hus
    (fun y hy => norm_smul_inv_norm hy) hx l rfl
  have h1 : frameDeriv e l v x = ‖v x‖ • frameDeriv e l u x +
      frameDeriv e l (fun y => ‖v y‖) x • u x := by
    have hvu : v = fun y => ‖v y‖ • u y := funext fun y => by
      by_cases hy : v y = 0
      · simp [hy]
      · rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
    conv_lhs => rw [hvu]
    exact frameDeriv_fun_smul e l
      (((contDiffAt_norm ℝ hx).contMDiffAt.comp x (hv x)).mdifferentiableAt (by simp))
      ((hus.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (v x)⁻¹ * frameDeriv e l v x = gaugeTransform e u 0 l x + c := by
    refine ⟨‖v x‖⁻¹ * frameDeriv e l (fun y => ‖v y‖) x, ?_⟩
    have h2 : (v x)⁻¹ = ‖v x‖⁻¹ • (u x)⁻¹ := by
      rw [hu, smul_inv₀, inv_inv, smul_smul, inv_mul_cancel₀ hx', one_smul]
    have h3 : (u x)⁻¹ * u x = 1 := inv_mul_cancel₀ (smul_ne_zero (inv_ne_zero hx') hx)
    rw [h1, h2, gaugeTransform, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul, zero_add, mul_add,
      smul_mul_smul_comm, inv_mul_cancel₀ hx', one_smul, smul_mul_smul_comm, h3]
    exact congrArg _ (Algebra.algebraMap_eq_smul_one (A := ℍ[ℝ]) _).symm
  rw [hc]
  ext <;> simp [hre]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The derivatives of a function of the norm. -/
theorem frameDeriv_comp_norm_sq {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v x) (l : Fin 4) :
    frameDeriv e l (fun y => ψ (‖v y‖ ^ 2)) x =
      2 * deriv ψ (‖v x‖ ^ 2) * ‖v x‖ ^ 2 * ((v x)⁻¹ * frameDeriv e l v x).re := by
  have h1 := (hψ (‖v x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt (v x)
    (hasStrictFDerivAt_norm_sq (v x)).hasFDerivAt
  have h2 : ∀ w : ℍ[ℝ], inner ℝ (v x) w = ‖v x‖ ^ 2 * ((v x)⁻¹ * w).re := fun w => by
    by_cases hx : v x = 0
    · simp [hx]
    · rw [Quaternion.inv_def, smul_mul_assoc, Quaternion.re_smul,
        Quaternion.normSq_eq_norm_mul_self, ← sq, smul_eq_mul,
        mul_inv_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), Quaternion.inner_def]
      simp
  rw [show (fun y => ψ (‖v y‖ ^ 2)) = fun y => (ψ ∘ fun z => ‖z‖ ^ 2) (v y) from rfl,
    frameDeriv_comp_left h1.differentiableAt hv, h1.fderiv]
  simp only [smul_apply, innerSL_apply_apply, h2, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The three-form `⟨a ∧ a ∧ a⟩` of the logarithmic derivative of a normalised function and the
derivatives of a function of the norm. -/
theorem sum_frameDeriv_mul_wedgeField_normalize {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (x : M) :
    ∑ l, frameDeriv e l (fun y => ψ (‖v y‖ ^ 2)) x *
        wedgeField (fun i => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) 0 i x)
          (fun i j => ⁅gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) 0 i x,
            gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) 0 j x⁆) l =
      -12 * (deriv ψ (‖v x‖ ^ 2) * (‖v x‖ ^ 2)⁻¹ *
        quaternionBasis.det fun l => frameDeriv e l v x) := by
  simp only [frameDeriv_comp_norm_sq hψ ((hv x).mdifferentiableAt (by simp))]
  by_cases hx : v x = 0
  · simp [hx]
  · have h3 := sum_re_mul_wedgeField_im fun l => (v x)⁻¹ * frameDeriv e l v x
    rw [det_quaternionBasis_mul] at h3
    simp only [gaugeTransform_normalize hv hx, mul_assoc, ← Finset.mul_sum]
    rw [h3, norm_inv]
    have := norm_ne_zero_iff.2 hx
    field_simp
    ring

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}

/-- **The difference of two charges is the degree of a function with zeros** which brings the
connections together outside a compact set. -/
theorem charge_sub_charge_eq_integral_det (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hEB : Integrable (energyDensity he B) (frameVolume e))
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) {L : Set M} (hL : IsCompact L) (hvL : ∀ x ∉ L, ‖v x‖ = 1)
    (h2 : ∀ i, MemLp (fun x => gaugeTransform e v A i x - B i x) 2 ((frameVolume e).restrict Lᶜ))
    (h4 : ∀ i, MemLp (fun x => gaugeTransform e v A i x - B i x) 4 ((frameVolume e).restrict Lᶜ))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {c : ℝ} (hc : 0 < c) (hψ0 : ∀ t ≤ c, ψ t = 0)
    (hψ1 : ψ 1 = 1) :
    charge he B - charge he A = (Real.pi ^ 2)⁻¹ * ∫ x, deriv ψ (‖v x‖ ^ 2) * (‖v x‖ ^ 2)⁻¹ *
      quaternionBasis.det (fun l => frameDeriv e l v x) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set u : M → ℍ[ℝ] := fun y => ‖v y‖⁻¹ • v y with hu
  set χ : M → ℝ := fun x => ψ (‖v x‖ ^ 2) with hχdef
  have hO : IsOpen {y | v y ≠ 0} := isOpen_ne.preimage hv.continuous
  have hus : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u {y | v y ≠ 0} := contMDiffOn_normalize hv
  have hu1 : ∀ y ∈ {y | v y ≠ 0}, ‖u y‖ = 1 := fun y hy => norm_smul_inv_norm hy
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ :=
    hψ.contMDiff.comp ((contDiff_norm_sq ℝ).contMDiff.comp hv)
  have hχO : tsupport χ ⊆ {y | v y ≠ 0} := by
    have h3 : IsClosed {x | c ≤ ‖v x‖ ^ 2} :=
      isClosed_le continuous_const (hv.continuous.norm.pow 2)
    refine (closure_minimal (fun x hx => ?_) h3).trans fun x (hx : c ≤ ‖v x‖ ^ 2) h4 => ?_
    · by_contra h4
      exact hx (hψ0 _ (not_le.1 h4).le)
    · rw [h4, norm_zero, zero_pow two_ne_zero] at hx
      exact hx.not_gt hc
  have hχL : ∀ x ∉ L, χ x = 1 := fun x hx => by
    simp only [hχdef]
    rw [hvL x hx, one_pow, hψ1]
  have huv : ∀ x ∉ L, u =ᶠ[𝓝 x] v := fun x hx => by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp only [hu]
    rw [hvL y hy, inv_one, one_smul]
  have hmem : ∀ (p : ℝ≥0∞) (i : Fin 4),
      MemLp (fun x => gaugeTransform e v A i x - B i x) p ((frameVolume e).restrict Lᶜ) →
        MemLp (fun x => χ x • (gaugeTransform e u A i x - B i x)) p (frameVolume e) := fun p i =>
    memLp_of_compl (((contMDiff_smul_gaugeTransform he hO hus hu1 hχ hχO hA i).sub
      (hχ.smul (hB i))).congr fun x => smul_sub (χ x) _ _).continuous hL fun x hx => by
        rw [hχL x hx, one_smul, gaugeTransform_congr (huv x hx)]
  have h := charge_sub_charge_eq he hA hB hO hus hu1 hχ hχO hτ hA0 hB0 hEA hEB
    (HasCompactSupport.intro hL fun x hx => by rw [hχL x hx, sub_self])
    (fun i => hmem 2 i (h2 i)) fun i => hmem 4 i (h4 i)
  rw [integral_congr_ae (ae_of_all _ (sum_frameDeriv_mul_wedgeField_normalize
    (hψ.differentiable (by simp)) hv)), integral_const_mul] at h
  rw [← neg_sub, h]
  have := Real.pi_ne_zero
  field_simp

end FurtherProofs.PropertyP
