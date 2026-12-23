/-
Families of smooth functions that depend smoothly on a parameter in the mean.
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.L2Space
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Joint smoothness from smoothness in the mean

A family `f s` of smooth functions with locally uniform bounds on the derivatives, which depends on
the parameter `s` smoothly in the mean, is smooth in `s` and in the point together.

Cut off, the functions have Fourier transforms which decrease rapidly, uniformly in `s`.  Each value
of these is a smooth function of `s`, with bounds that do not depend on the frequency.  So the
Fourier transform in both variables decreases rapidly in each of them, hence in both together, and
the family is smooth by Fourier inversion.

## Main results

* `FurtherProofs.InstantonKnot.contDiffOn_prod_of_contDiffOn_Lp`: the theorem.
-/

open MeasureTheory Set Filter FourierTransform
open scoped Topology ContDiff SchwartzMap RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

section Fourier

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The decrease of a Fourier transform in terms of the derivatives of the function. -/
theorem pow_mul_norm_fourier_le (f : 𝓢(X, ℂ)) (n : ℕ) (w : X) :
    ‖w‖ ^ n * ‖𝓕 f w‖ ≤ 2 ^ n * ∑ j ∈ Finset.range (n + 1), ∫ v, ‖iteratedFDeriv ℝ j f v‖ := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f.smooth ⊤)
    (fun k n _ _ => f.integrable_pow_mul_iteratedFDeriv volume k n) (k := 0) (n := n) le_top
    le_top w
  simpa [SchwartzMap.fourier_coe] using h

/-- Functions that decrease rapidly in each of two variables decrease rapidly in both. -/
theorem integrable_pow_mul_norm {c : E × X → ℂ} (hc : AEStronglyMeasurable c (volume.prod volume))
    (hE : ∀ n : ℕ, ∃ C, ∀ p, ‖p.1‖ ^ n * ‖c p‖ ≤ C)
    (hX : ∀ n : ℕ, ∃ C, ∀ p, ‖p.2‖ ^ n * ‖c p‖ ≤ C) (n : ℕ) :
    Integrable (fun p => ‖p‖ ^ n * ‖c p‖) (volume.prod volume) := by
  have key : ∀ {a : E × X → ℝ}, (∀ p, 0 ≤ a p) → (∀ n : ℕ, ∃ C, ∀ p, a p ^ n * ‖c p‖ ≤ C) →
      ∀ n : ℕ, ∃ C, ∀ p, (1 + a p) ^ n * ‖c p‖ ≤ C := fun {a} ha h n => by
    obtain ⟨C₀, h0⟩ := h 0
    obtain ⟨C, h1⟩ := h n
    refine ⟨2 ^ (n - 1) * (C₀ + C), fun p => ?_⟩
    have h2 := mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (ha p) n) (norm_nonneg (c p))
    have h3 : ‖c p‖ + a p ^ n * ‖c p‖ ≤ C₀ + C := add_le_add (by simpa using h0 p) (h1 p)
    calc (1 + a p) ^ n * ‖c p‖ ≤ 2 ^ (n - 1) * (1 ^ n + a p ^ n) * ‖c p‖ := h2
      _ = 2 ^ (n - 1) * (‖c p‖ + a p ^ n * ‖c p‖) := by ring
      _ ≤ _ := by gcongr
  set r := Module.finrank ℝ E + 1 with hr
  set r' := Module.finrank ℝ X + 1 with hr'
  obtain ⟨C₁, h1⟩ := key (fun p => norm_nonneg p.1) hE ((n + r) * 2)
  obtain ⟨C₂, h2⟩ := key (fun p => norm_nonneg p.2) hX ((n + r') * 2)
  refine (((integrable_one_add_norm (E := E) (μ := volume) (r := r) (by simp [hr])).mul_prod
    (integrable_one_add_norm (E := X) (μ := volume) (r := r') (by simp [hr']))).const_mul
      (C₁ + C₂)).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact (continuous_norm.pow n).aestronglyMeasurable.mul hc.norm
  · rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, ← mul_inv,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h3 : ‖p‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      have h4 := mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
      exact max_le (by linarith [norm_nonneg p.2]) (by linarith [norm_nonneg p.1])
    calc ‖p‖ ^ n * ‖c p‖ * ((1 + ‖p.1‖) ^ r * (1 + ‖p.2‖) ^ r')
        ≤ ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ^ n * ‖c p‖ *
          ((1 + ‖p.1‖) ^ r * (1 + ‖p.2‖) ^ r') := by gcongr
      _ = (1 + ‖p.1‖) ^ (n + r) * (1 + ‖p.2‖) ^ (n + r') * ‖c p‖ := by
        rw [mul_pow, pow_add, pow_add]
        ring
      _ ≤ ((1 + ‖p.1‖) ^ ((n + r) * 2) + (1 + ‖p.2‖) ^ ((n + r') * 2)) * ‖c p‖ := by
        gcongr
        rw [pow_mul, pow_mul]
        nlinarith [sq_nonneg ((1 + ‖p.1‖) ^ (n + r) - (1 + ‖p.2‖) ^ (n + r')),
          sq_nonneg ((1 + ‖p.1‖) ^ (n + r)), sq_nonneg ((1 + ‖p.2‖) ^ (n + r'))]
      _ ≤ C₁ + C₂ := by
        rw [add_mul]
        exact add_le_add (h1 p) (h2 p)

/-- Fourier inversion for Schwartz functions, with the integral written out. -/
theorem integral_fourierChar_smul_fourier (f : 𝓢(X, ℂ)) (x : X) :
    ∫ v, 𝐞 ⟪v, x⟫ • 𝓕 f v = f x := by
  have h := congrArg (fun u : 𝓢(X, ℂ) => u x) (fourierInv_fourier_eq (F := 𝓢(X, ℂ)) f)
  rwa [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h

/-- **Joint smoothness from Fourier transforms.**  A family `g` of Schwartz functions whose Fourier
transforms `h` decrease rapidly in the mean over the parameter, and whose values at each frequency
are functions of the parameter with rapidly decreasing Fourier transforms, uniformly in the
frequency, is jointly smooth. -/
theorem contDiff_of_fourier {g : E → 𝓢(X, ℂ)} {h : X → 𝓢(E, ℂ)}
    (hgh : ∀ s ξ, h ξ s = 𝓕 (g s) ξ) (hA : ∀ n : ℕ, ∃ C, ∀ ξ, ‖ξ‖ ^ n * ∫ s, ‖h ξ s‖ ≤ C)
    (hB : ∀ n : ℕ, ∃ C, ∀ ξ η, ‖η‖ ^ n * ‖𝓕 (h ξ) η‖ ≤ C) :
    ContDiff ℝ ∞ fun p : E × X => g p.1 p.2 := by
  let c : E × X → ℂ := fun p => 𝓕 (h p.2) p.1
  have hhm : StronglyMeasurable fun q : E × X => h q.2 q.1 :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun s ξ => h ξ s)
      (fun ξ => (h ξ).continuous) fun s => by
        simp only [hgh]
        exact (𝓕 (g s)).continuous.stronglyMeasurable
  have hcm : StronglyMeasurable c := by
    have h1 : StronglyMeasurable fun q : (E × X) × E => 𝐞 (-⟪q.2, q.1.1⟫) • h q.1.2 q.2 :=
      (Real.continuous_fourierChar.comp (by fun_prop)).stronglyMeasurable.smul
        (hhm.comp_measurable (measurable_snd.prodMk measurable_fst.snd))
    exact h1.integral_prod_right'
  have hint := integrable_pow_mul_norm hcm.aestronglyMeasurable (fun n => (hB n).imp fun C h p =>
    h p.2 p.1) fun n => (hA n).imp fun C h p => (mul_le_mul_of_nonneg_left
      (VectorFourier.norm_fourierIntegral_le_integral_norm ..) (by positivity)).trans (h p.2)
  let L : (E × X) →L[ℝ] (E × X) →L[ℝ] ℝ :=
    -((innerSL ℝ).bilinearComp (.fst ℝ E X) (.fst ℝ E X) +
      (innerSL ℝ).bilinearComp (.snd ℝ E X) (.snd ℝ E X))
  have hci : Integrable c (volume.prod volume) := by
    have := hint 0
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff hcm.aestronglyMeasurable).1 this
  have he : (fun p : E × X => g p.1 p.2) =
      VectorFourier.fourierIntegral 𝐞 (volume.prod volume) L.toLinearMap₁₂ c := by
    funext p
    have h1 := (VectorFourier.fourierIntegral_convergent_iff (L := L.toLinearMap₁₂)
      Real.continuous_fourierChar L.continuous₂ p).2 hci
    rw [VectorFourier.fourierIntegral]
    refine Eq.trans ?_ (integral_prod_symm _ h1).symm
    have h3 : ∀ y x, 𝐞 (-L.toLinearMap₁₂ (x, y) p) • c (x, y) =
        𝐞 ⟪y, p.2⟫ • 𝐞 ⟪x, p.1⟫ • 𝓕 (h y) x := fun y x => by
      rw [smul_smul, ← AddChar.map_add_eq_mul]
      exact congrArg (fun r : ℝ => 𝐞 r • 𝓕 (h y) x)
        ((neg_neg (⟪x, p.1⟫ + ⟪y, p.2⟫)).trans (add_comm _ _))
    have h4 : ∀ y, ∫ x, 𝐞 ⟪y, p.2⟫ • 𝐞 ⟪x, p.1⟫ • 𝓕 (h y) x = 𝐞 ⟪y, p.2⟫ • 𝓕 (g p.1) y :=
      fun y => by
        rw [← hgh, ← integral_fourierChar_smul_fourier, Circle.smul_def, ← integral_smul]
        rfl
    simp only [h3, h4, integral_fourierChar_smul_fourier]
  rw [he]
  exact VectorFourier.contDiff_fourierIntegral L fun n _ => hint n

end Fourier

/-- Bounds that are uniform near each parameter are uniform on compact sets of parameters. -/
theorem exists_forall_le_of_eventually {E X : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsCompact S) {K : Set X} {a : E → X → ℝ}
    (h : ∀ s ∈ S, ∃ C, ∀ᶠ s' in 𝓝 s, ∀ x ∈ K, a s' x ≤ C) :
    ∃ C, ∀ s ∈ S, ∀ x ∈ K, a s x ≤ C := by
  refine hS.induction_on (p := fun S => ∃ C, ∀ s ∈ S, ∀ x ∈ K, a s x ≤ C) ⟨0, by simp⟩
    (fun S T hST ⟨C, hC⟩ => ⟨C, fun s hs => hC s (hST hs)⟩) (fun S T ⟨C, hC⟩ ⟨D, hD⟩ =>
      ⟨max C D, fun s hs x hx => hs.elim (fun h => (hC s h x hx).trans (le_max_left _ _))
        fun h => (hD s h x hx).trans (le_max_right _ _)⟩) fun s hs => ?_
  obtain ⟨C, hC⟩ := h s hs
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun s' hs' => hs'⟩

section CutOff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- A function that is smooth on an open set, cut off inside of the set, is smooth. -/
theorem contDiff_bump_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : X}
    (χ : ContDiffBump c) {V : Set X} (hV : IsOpen V) (hχ : Metric.closedBall c χ.rOut ⊆ V)
    {F : X → W} (hF : ContDiffOn ℝ ∞ F V) : ContDiff ℝ ∞ fun s => χ s • F s :=
  contDiff_iff_contDiffAt.2 fun s => by
    by_cases h : s ∈ tsupport χ
    · exact χ.contDiffAt.smul (hF.contDiffAt (hV.mem_nhds (hχ (χ.tsupport_eq ▸ h))))
    · refine contDiffAt_const (c := (0 : W)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with t ht
      simp [ht]

/-- The Fourier transforms of the cut off functions decrease rapidly, uniformly in the parameter. -/
theorem exists_forall_pow_mul_norm_fourier_le [MeasurableSpace X] [BorelSpace X] {E : Type*}
    [TopologicalSpace E] {S : Set E} (hS : IsCompact S) {U : Set X} (hU : IsOpen U) {x₀ : X}
    (ψ : ContDiffBump x₀) (hψ : Metric.closedBall x₀ ψ.rOut ⊆ U) {f : E → X → ℂ}
    (hx : ∀ s ∈ S, ContDiffOn ℝ ∞ (f s) U)
    (hb : ∀ s ∈ S, ∀ m : ℕ, ∃ C, ∀ᶠ s' in 𝓝 s, ∀ x ∈ Metric.closedBall x₀ ψ.rOut,
      ‖iteratedFDeriv ℝ m (f s') x‖ ≤ C) {g : E → 𝓢(X, ℂ)}
    (hg : ∀ s ∈ S, ∀ x, g s x = ψ x • f s x) (n : ℕ) :
    ∃ C, ∀ s ∈ S, ∀ ξ, ‖ξ‖ ^ n * ‖𝓕 (g s) ξ‖ ≤ C := by
  set K := Metric.closedBall x₀ ψ.rOut
  have hK : IsCompact K := isCompact_closedBall _ _
  choose D hD using fun j => exists_forall_le_of_eventually hS fun s hs => hb s hs j
  choose P hP using fun j : ℕ => hK.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j ψ)
    (ψ.contDiff (n := j)).continuous_iteratedFDeriv'.continuousOn
  have h3 : ∀ (j : ℕ), ∀ s ∈ S, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (g s) x‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * P i * D (j - i) := fun j s hs x hxK => by
    have h4 := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (N := ∞) (n := j) ψ.contDiff.contDiffOn
      (hx s hs) hU.uniqueDiffOn (hψ hxK) (mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ hU (hψ hxK)] at h4
    rw [show (g s : X → ℂ) = fun y => ψ y • f s y from funext (hg s hs)]
    refine h4.trans (Finset.sum_le_sum fun i _ => ?_)
    gcongr
    · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hP i x hxK))
    · exact hP i x hxK
    · exact hD (j - i) s hs x hxK
  refine ⟨2 ^ n * ∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * P i * D (j - i)) * volume.real K, fun s hs ξ =>
      (pow_mul_norm_fourier_le (g s) n ξ).trans ?_⟩
  gcongr with j
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  · exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
      fun x hx => (norm_norm _).trans_le (h3 j s hs x hx))
  · intro x hxK
    have h5 : x ∉ tsupport (g s) := fun h => hxK <| ψ.tsupport_eq.subset <| closure_mono
      (fun y hy => left_ne_zero_of_smul (hg s hs y ▸ hy : ψ y • f s y ≠ 0)) h
    rw [norm_eq_zero]
    exact Function.notMem_support.1 fun h => h5 (support_iteratedFDeriv_subset j h)

/-- Each value of the Fourier transform of a cut off function depends on the function linearly and
continuously in the mean, uniformly in the frequency. -/
theorem exists_clm_eq_fourier [MeasurableSpace X] [BorelSpace X] {x₀ : X} (ψ : ContDiffBump x₀) :
    ∃ B : ℝ, ∀ ξ, ∃ ℓ : Lp ℂ 2 (volume.restrict (Metric.closedBall x₀ ψ.rOut)) →L[ℝ] ℂ,
      ‖ℓ‖ ≤ B ∧ ∀ (F : Lp ℂ 2 (volume.restrict (Metric.closedBall x₀ ψ.rOut))) (f : X → ℂ)
        (g : 𝓢(X, ℂ)), F =ᵐ[volume.restrict (Metric.closedBall x₀ ψ.rOut)] f →
          (∀ x, g x = ψ x • f x) → ℓ F = 𝓕 g ξ := by
  set K := Metric.closedBall x₀ ψ.rOut
  have hK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using (isCompact_closedBall x₀ ψ.rOut).measure_lt_top⟩
  refine ⟨measureUnivNNReal (volume.restrict K) ^ (2 : ENNReal).toReal⁻¹ * 1, fun ξ => ?_⟩
  let a : X → ℂ := fun x => ψ x • starRingEnd ℂ (𝐞 (-⟪x, ξ⟫))
  have ha : ∀ x, ‖a x‖ ≤ 1 := fun x => by
    rw [norm_smul, RCLike.norm_conj, Circle.norm_coe, mul_one, Real.norm_of_nonneg ψ.nonneg]
    exact ψ.le_one
  have hac : Continuous a := ψ.continuous.smul (Complex.continuous_conj.comp
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))))
  have hm : MemLp a 2 (volume.restrict K) :=
    MemLp.of_bound hac.aestronglyMeasurable 1 (Eventually.of_forall ha)
  refine ⟨(innerSL ℂ (hm.toLp a)).restrictScalars ℝ, ?_, fun F f g hF hg => ?_⟩
  · rw [ContinuousLinearMap.norm_restrictScalars, innerSL_apply_norm]
    exact Lp.norm_le_of_ae_bound zero_le_one (hm.coeFn_toLp.mono fun x hx => hx ▸ ha x)
  · have h0 : ∀ x ∉ K, 𝐞 (-⟪x, ξ⟫) • g x = 0 := fun x hx => by
      rw [hg, ψ.zero_of_le_dist (le_of_lt (by simpa [K] using hx)), zero_smul, smul_zero]
    rw [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, L2.inner_def,
      SchwartzMap.fourier_coe, Real.fourier_eq,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    refine integral_congr_ae ?_
    filter_upwards [hF, hm.coeFn_toLp] with x h1 h2
    rw [h1, h2, hg]
    simp [a, Circle.smul_def]
    ring

end CutOff

/-- Joint smoothness for complex functions and parameters in an inner product space. -/
theorem contDiffOn_prod_complex {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {V : Set E} {U : Set X} (hV : IsOpen V) (hU : IsOpen U) {f : E → X → ℂ}
    (hx : ∀ s ∈ V, ContDiffOn ℝ ∞ (f s) U)
    (hb : ∀ s ∈ V, ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ C, ∀ᶠ s' in 𝓝 s, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f s') x‖ ≤ C)
    (hs : ∀ K ⊆ U, IsCompact K → ∃ F : E → Lp ℂ 2 (volume.restrict K), ContDiffOn ℝ ∞ F V ∧
      ∀ s ∈ V, F s =ᵐ[volume.restrict K] f s) :
    ContDiffOn ℝ ∞ (fun p : E × X => f p.1 p.2) (V ×ˢ U) := by
  rintro ⟨s₀, x₀⟩ ⟨h₀ : s₀ ∈ V, h₁ : x₀ ∈ U⟩
  obtain ⟨R, hR, hRV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds h₀)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds h₁)
  let χ : ContDiffBump s₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let ψ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hK : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall _ _
  obtain ⟨F, hF, hFf⟩ := hs _ hrU hK
  have hg : ∀ s, ∃ u : 𝓢(X, ℂ), s ∈ V → ∀ x, u x = ψ x • f s x := fun s => by
    by_cases hs : s ∈ V
    · exact ⟨(ψ.hasCompactSupport.smul_right (f' := f s)).toSchwartzMap
        (contDiff_bump_smul ψ hU hrU (hx s hs)), fun _ _ => rfl⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose g hg using hg
  have hH : ContDiff ℝ ∞ fun s => χ s • F s := contDiff_bump_smul χ hV hRV hF
  have hHc : HasCompactSupport fun s => χ s • F s := χ.hasCompactSupport.smul_right
  obtain ⟨B, hB⟩ := exists_clm_eq_fourier ψ
  choose ℓ hℓ hef using hB
  let h : X → 𝓢(E, ℂ) := fun ξ => (hHc.comp_left (map_zero (ℓ ξ))).toSchwartzMap
    ((ℓ ξ).contDiff.comp hH)
  have h0 : ∀ s ∉ Metric.closedBall s₀ R, χ s = 0 := fun s hs =>
    χ.zero_of_le_dist (le_of_lt (by simpa [χ] using hs))
  have hh : ∀ ξ s, h ξ s = χ s • 𝓕 (g s) ξ := fun ξ s => by
    have h2 : h ξ s = χ s • ℓ ξ (F s) := (ℓ ξ).map_smul (χ s) (F s)
    by_cases hs : s ∈ Metric.closedBall s₀ R
    · rw [h2, hef ξ (F s) (f s) (g s) (hFf s (hRV hs)) (hg s (hRV hs))]
    · rw [h2, h0 s hs, zero_smul, zero_smul]
  have main := contDiff_of_fourier (g := fun s => χ s • g s) (h := h) (fun s ξ => ?_)
    (fun n => ?_) fun n => ?_
  · refine (main.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [χ.eventuallyEq_one.prod_inl_nhds x₀, ψ.eventuallyEq_one.prod_inr_nhds s₀,
      (hV.eventually_mem h₀).prod_inl_nhds x₀] with p h3 h4 h5
    simp [hg p.1 h5, h3, h4]
  · rw [hh, fourier_smul]
    rfl
  · obtain ⟨C, hC⟩ := exists_forall_pow_mul_norm_fourier_le (isCompact_closedBall s₀ R) hU ψ hrU
      (fun s hs => hx s (hRV hs)) (fun s hs => hb s (hRV hs) _ hrU hK) (fun s hs => hg s (hRV hs)) n
    refine ⟨∫ s, χ s * C, fun ξ => ?_⟩
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity)
      ((χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).mul_const C)
      (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Metric.closedBall s₀ R
    · have h3 := mul_le_mul_of_nonneg_left (hC s hs ξ) (χ.nonneg' s)
      simp only [hh, norm_smul, Real.norm_of_nonneg χ.nonneg]
      linarith
    · simp [hh, h0 s hs]
  · have h3 : ∀ (j : ℕ) ξ, ∫ s, ‖iteratedFDeriv ℝ j (h ξ) s‖ ≤
        ∫ s, B * ‖iteratedFDeriv ℝ j (fun s => χ s • F s) s‖ := fun j ξ =>
      integral_mono_of_nonneg (Eventually.of_forall fun s => norm_nonneg _)
        ((Continuous.integrable_of_hasCompactSupport
          (hH.of_le (mod_cast le_top)).continuous_iteratedFDeriv'.norm
          (hHc.iteratedFDeriv j).norm).const_mul B) (Eventually.of_forall fun s =>
            ((ℓ ξ).norm_iteratedFDeriv_comp_left hH.contDiffAt (mod_cast le_top)).trans
              (mul_le_mul_of_nonneg_right (hℓ ξ) (norm_nonneg _)))
    exact ⟨_, fun ξ η => (pow_mul_norm_fourier_le (h ξ) n η).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h3 j ξ) (by positivity))⟩

/-- **Joint smoothness.**  A family of smooth functions which depends smoothly on the parameter in
the mean on compact sets, with derivatives in the point that are bounded locally uniformly in the
parameter, is jointly smooth. -/
theorem contDiffOn_prod_of_contDiffOn_Lp {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {V : Set E} {U : Set X} (hV : IsOpen V) (hU : IsOpen U)
    {f : E → X → W} (hx : ∀ s ∈ V, ContDiffOn ℝ ∞ (f s) U)
    (hb : ∀ s ∈ V, ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ C, ∀ᶠ s' in 𝓝 s, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f s') x‖ ≤ C)
    (hs : ∀ K ⊆ U, IsCompact K → ∃ F : E → Lp W 2 (volume.restrict K), ContDiffOn ℝ ∞ F V ∧
      ∀ s ∈ V, F s =ᵐ[volume.restrict K] f s) :
    ContDiffOn ℝ ∞ (fun p : E × X => f p.1 p.2) (V ×ˢ U) := by
  let e := toEuclidean (E := E)
  have key (φ : W →L[ℝ] ℂ) : ContDiffOn ℝ ∞ (fun p : E × X => φ (f p.1 p.2)) (V ×ˢ U) := by
    have h1 := contDiffOn_prod_complex (hV.preimage e.symm.continuous) hU
      (f := fun s x => φ (f (e.symm s) x)) (fun s hs => φ.contDiff.comp_contDiffOn (hx _ hs))
      (fun s hs K hKU hK m => ?_) fun K hKU hK => ?_
    · have h2 := h1.comp (s := V ×ˢ U) (f := fun p : E × X => (e p.1, p.2)) (by fun_prop)
        fun p hp => by simpa using hp
      simpa [Function.comp_def] using h2
    · obtain ⟨C, hC⟩ := hb _ hs K hKU hK m
      refine ⟨‖φ‖ * C, (e.symm.continuous.continuousAt.eventually
        (hC.and (hV.eventually_mem hs))).mono fun s' h x hxK => ?_⟩
      exact (φ.norm_iteratedFDeriv_comp_left ((hx _ h.2).contDiffAt (hU.mem_nhds (hKU hxK)))
        (mod_cast le_top)).trans (mul_le_mul_of_nonneg_left (h.1 x hxK) (norm_nonneg _))
    · obtain ⟨F, hF, hFf⟩ := hs K hKU hK
      exact ⟨fun s => φ.compLpL 2 (volume.restrict K) (F (e.symm s)),
        (φ.compLpL 2 (volume.restrict K)).contDiff.comp_contDiffOn
          (hF.comp e.symm.contDiff.contDiffOn fun _ h => h),
        fun s hs => (φ.coeFn_compLpL _).trans ((hFf _ hs).fun_comp φ)⟩
  rw [← (toEuclidean (E := W)).comp_contDiffOn_iff, contDiffOn_euclidean]
  exact fun i => Complex.reCLM.contDiff.comp_contDiffOn (key (Complex.ofRealCLM.comp
    ((EuclideanSpace.proj i).comp (toEuclidean (E := W)).toContinuousLinearMap)))

end FurtherProofs.InstantonKnot
