/-
A tiled simply connected domain read in the upper half-plane.
-/
import Canon.Lemmas.Kleinian.Gluing.TypicalPoints
import Canon.Lemmas.Kleinian.PoincareSeries.CosetTheta
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain

/-!
# Masses in a half-plane chart

Let `h` map the upper half-plane injectively onto `V` and let a group tile `V`.  The group then
acts on the half-plane by isometries, with the preimage of the tile as fundamental domain.  A
density on `V` that the group carries to itself with the Jacobian becomes an invariant density
against the hyperbolic area, with the same integral over the tile.

## Main definitions

* `Kleinian.Gluing.chartDensity`: a density in the chart.

## Main results

* `Kleinian.Gluing.exists_chartAction`: the action on the half-plane.
* `Kleinian.Gluing.setLIntegral_chartDensity`: integrals in the chart.
* `Kleinian.Gluing.exists_invariant_density`: an almost invariant density made invariant.
* `Kleinian.Gluing.exists_chartModel`: a differential in the chart.
* `Kleinian.Gluing.exists_typical_chart`: the typical points of a differential on a tiled domain.
-/

open MeasureTheory Set Filter Topology Function Metric Complex Kleinian.PoincareSeries Pointwise
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- A density on the image of the half-plane under `h`, as a density against the hyperbolic
area. -/
def chartDensity (h : ℂ → ℂ) (g : ℂ → ℝ≥0∞) (τ : ℍ) : ℝ≥0∞ :=
  ENNReal.ofReal (τ.im ^ 2) * (ENNReal.ofReal (normSq (deriv h τ)) * g (h τ))

variable {h : ℂ → ℂ} {g : ℂ → ℝ≥0∞}

/-- A map holomorphic on the half-plane is continuous there. -/
theorem continuous_chart (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) :
    Continuous fun τ : ℍ => h τ :=
  hh.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos

/-- Measurable densities give measurable densities in the chart. -/
theorem measurable_chartDensity (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hg : Measurable g) :
    Measurable (chartDensity h g) := by
  have hd : Continuous fun τ : ℍ => deriv h τ :=
    (hh.deriv (isOpen_lt continuous_const continuous_im)).continuousOn.comp_continuous
      UpperHalfPlane.continuous_coe fun τ => τ.im_pos
  exact ((UpperHalfPlane.continuous_im.pow 2).measurable.ennreal_ofReal).mul
    (((continuous_normSq.comp hd).measurable.ennreal_ofReal).mul
      (hg.comp (continuous_chart hh).measurable))

/-- **Integrals in the chart.** -/
theorem setLIntegral_chartDensity (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hinj : InjOn h {z : ℂ | 0 < z.im})
    (hg : Measurable g) {S : Set ℍ} (hS : MeasurableSet S) :
    ∫⁻ τ in S, chartDensity h g τ = ∫⁻ z in (fun τ : ℍ => h τ) '' S, g z := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set S' : Set ℂ := (↑) '' S
  have hS' : MeasurableSet S' := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 hS
  have hsub : S' ⊆ {z : ℂ | 0 < z.im} := image_subset_iff.2 fun τ _ => τ.im_pos
  -- a measurable density on all of the plane
  set u : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (normSq (deriv h z)) *
    g ({z : ℂ | 0 < z.im}.piecewise h (fun _ => 0) z)
  have hu : Measurable u :=
    ((continuous_normSq.measurable.comp (measurable_deriv h)).ennreal_ofReal).mul
      (hg.comp (hh.continuousOn.measurable_piecewise continuousOn_const hopen.measurableSet))
  have hcd : ∀ τ : ℍ, chartDensity h g τ = ENNReal.ofReal (τ.im ^ 2) * u τ := fun τ => by
    simp only [chartDensity, u,
      piecewise_eq_of_mem _ _ _ (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)]
  rw [lintegral_congr hcd, setLIntegral_sq_mul hS hu, ← image_image h,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS'
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ)
    (fun z hz => ((hh.differentiableAt (hopen.mem_nhds (hsub hz))).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ).hasFDerivWithinAt) (hinj.mono hsub)]
  refine setLIntegral_congr_fun hS' fun z hz => ?_
  simp only [u, piecewise_eq_of_mem _ _ _ (hsub hz)]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, abs_of_nonneg (normSq_nonneg _)]

/-- A null set has null preimage in the chart. -/
theorem volume_preimage_chart_eq_zero (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hinj : InjOn h {z : ℂ | 0 < z.im})
    {N : Set ℂ} (hN : volume N = 0) : volume ((fun τ : ℍ => h τ) ⁻¹' N) = 0 := by
  obtain ⟨N', hsub, hN'm, hN'⟩ := exists_measurable_superset_of_null hN
  refine measure_mono_null (preimage_mono hsub) ?_
  have hm := (continuous_chart hh).measurable hN'm
  have h0 := setLIntegral_chartDensity (g := fun _ => 1) hh hinj measurable_const hm
  rw [setLIntegral_measure_zero _ _ (measure_mono_null (image_preimage_subset _ _) hN'),
    setLIntegral_eq_zero_iff hm (measurable_chartDensity hh measurable_const)] at h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0] with τ hτ hmem
  have hne := StableMappingClass.Moduli.deriv_ne_zero_of_injOn
    (isOpen_lt continuous_const continuous_im) hh hinj τ.im_pos
  have hz := hτ hmem
  simp [chartDensity, τ.im_ne_zero, (normSq_pos.2 hne).not_ge] at hz

variable {Γ : Type*} [Group Γ] {T : Γ → ℂ → ℂ} {V D : Set ℂ}

/-- **The action on the half-plane.**  The group of a tiled domain acts on the half-plane by
isometries, as real Möbius maps, with the preimage of the tile as fundamental domain. -/
theorem exists_chartAction (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hinj : InjOn h {z : ℂ | 0 < z.im})
    (himage : h '' {z : ℂ | 0 < z.im} = V) (htile : IsTiling T V D) :
    ∃ (_ : MulAction Γ ℍ) (_ : IsIsometricSMul Γ ℍ) (_ : SMulInvariantMeasure Γ ℍ volume),
      (∀ a : Γ, ∃ M : SL(2, ℝ), ∀ σ : ℍ, a • σ = M • σ) ∧
      (∀ (a : Γ) (τ : ℍ), h ↑(a • τ) = T a (h τ)) ∧
      IsFundamentalDomain Γ ((fun τ : ℍ => h τ) ⁻¹' D) (volume : Measure ℍ) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set inv : ℂ → ℂ := invFunOn h {z : ℂ | 0 < z.im}
  have hinvd : DifferentiableOn ℂ inv V :=
    himage ▸ Uniformisation.differentiableOn_invFunOn hopen hh hinj
  have hmem : ∀ {z : ℂ}, 0 < z.im → h z ∈ V := fun hz => himage ▸ mem_image_of_mem h hz
  have hpos : ∀ w ∈ V, 0 < (inv w).im ∧ h (inv w) = w := fun w hw => by
    obtain ⟨z, hz, hzw⟩ := himage ▸ hw
    exact ⟨invFunOn_mem ⟨z, hz, hzw⟩, invFunOn_eq ⟨z, hz, hzw⟩⟩
  let act : Γ → ℍ → ℍ := fun a τ =>
    ⟨inv (T a (h τ)), (hpos _ (htile.mapsTo a (hmem τ.im_pos))).1⟩
  have hact : ∀ a τ, h ↑(act a τ) = T a (h τ) := fun a τ =>
    (hpos _ (htile.mapsTo a (hmem τ.im_pos))).2
  have hext : ∀ {σ τ : ℍ}, h σ = h τ → σ = τ := fun {σ τ} e =>
    UpperHalfPlane.ext (hinj σ.im_pos τ.im_pos e)
  let A : MulAction Γ ℍ :=
    { smul := act
      one_smul := fun τ => hext (by
        show h ↑(act 1 τ) = _
        rw [hact, htile.map_one _ (hmem τ.im_pos)])
      mul_smul := fun a b τ => hext (by
        show h ↑(act (a * b) τ) = h ↑(act a (act b τ))
        rw [hact, hact, hact, htile.map_mul a b _ (hmem τ.im_pos)]) }
  have hsmul : ∀ (a : Γ) (τ : ℍ), h ↑(a • τ) = T a (h τ) := hact
  have hd : ∀ a : Γ, DifferentiableOn ℂ
      (fun z => ((a • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) {z : ℂ | 0 < z.im} := fun a => by
    refine DifferentiableOn.congr (f := fun z => inv (T a (h z))) ?_ fun z hz => ?_
    · exact hinvd.comp ((htile.differentiableOn a).comp hh fun z hz => hmem hz)
        fun z hz => htile.mapsTo a (hmem hz)
    · rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      rfl
  have hM : ∀ a : Γ, ∃ M : SL(2, ℝ), ∀ σ : ℍ, a • σ = M • σ := fun a =>
    Uniformisation.exists_smul_eq_of_differentiableOn (MulAction.toPerm a) (hd a) (hd a⁻¹)
  have iso : IsIsometricSMul Γ ℍ := ⟨fun a => by
    obtain ⟨M, hMa⟩ := hM a
    rw [show (fun σ : ℍ => a • σ) = fun σ => M • σ from funext hMa]
    exact isometry_smul ℍ M⟩
  have hinvm : SMulInvariantMeasure Γ ℍ (volume : Measure ℍ) := ⟨fun a s hs => by
    obtain ⟨M, hMa⟩ := hM a
    rw [show (fun σ : ℍ => a • σ) = fun σ => (M : GL (Fin 2) ℝ) • σ from funext hMa]
    exact SMulInvariantMeasure.measure_preimage_smul _ hs⟩
  refine ⟨A, iso, hinvm, hM, hsmul, ?_⟩
  have himg : ∀ a : Γ, a • ((fun τ : ℍ => h τ) ⁻¹' D) = (fun τ : ℍ => h τ) ⁻¹' (T a '' D) := by
    intro a
    ext τ
    rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, mem_preimage]
    refine ⟨fun hτ => ⟨_, hτ, by rw [← hsmul, smul_inv_smul]⟩, ?_⟩
    rintro ⟨w, hw, hwτ⟩
    obtain ⟨hw0, hw1⟩ := hpos w (htile.subset hw)
    rw [← hw1] at hwτ hw
    rw [← hext ((hsmul a ⟨_, hw0⟩).trans hwτ), inv_smul_smul]
    exact hw
  refine ⟨((continuous_chart hh).measurable htile.measurableSet).nullMeasurableSet, ?_, ?_⟩
  · rw [ae_iff]
    refine measure_mono_null ?_ (volume_preimage_chart_eq_zero hh hinj (ae_le_set.1 htile.cover))
    intro τ hτ
    refine ⟨hmem τ.im_pos, fun hmem' => hτ ?_⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hmem'
    exact ⟨a⁻¹, mem_smul_set_iff_inv_smul_mem.1 (himg a ▸ ha)⟩
  · intro a b hab
    rw [Function.onFun, AEDisjoint, himg, himg, ← preimage_inter]
    exact volume_preimage_chart_eq_zero hh hinj (htile.aedisjoint hab)

/-- The chain rule for a real Möbius map that the chart carries to a holomorphic map. -/
theorem deriv_chart_smul (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) {M : SL(2, ℝ)} {τ : ℍ}
    {S : ℂ → ℂ} (hS : DifferentiableAt ℂ S (h τ)) (heq : ∀ σ : ℍ, h ↑(M • σ) = S (h σ)) :
    deriv S (h τ) * deriv h τ =
      deriv h ↑(M • τ) / UpperHalfPlane.denom (M : GL (Fin 2) ℝ) τ ^ 2 := by
  set A : GL (Fin 2) ℝ := (M : GL (Fin 2) ℝ) with hA
  have hdet : A.val.det = 1 := by simp [hA]
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hh' : ∀ x : ℍ, HasDerivAt h (deriv h x) x := fun x =>
    (hh.differentiableAt (hopen.mem_nhds x.im_pos)).hasDerivAt
  have h1 : HasDerivAt (fun z => h ↑(A • UpperHalfPlane.ofComplex z))
      (deriv h ↑(A • τ) * (A.val.det / UpperHalfPlane.denom A τ ^ 2)) τ := by
    refine HasDerivAt.comp _ ?_
      (UpperHalfPlane.hasStrictDerivAt_smul (hdet ▸ one_pos) τ).hasDerivAt
    simpa using hh' (A • τ)
  have h2 : HasDerivAt (fun z => S (h z)) (deriv S (h τ) * deriv h τ) τ :=
    hS.hasDerivAt.comp _ (hh' τ)
  have hev : (fun z => S (h z)) =ᶠ[𝓝 (τ : ℂ)] fun z => h ↑(A • UpperHalfPlane.ofComplex z) := by
    filter_upwards [hopen.mem_nhds τ.im_pos] with z hz
    lift z to ℍ using hz
    rw [UpperHalfPlane.ofComplex_apply]
    exact (heq z).symm
  rw [(h2.congr_of_eventuallyEq hev.symm).unique h1, hdet, ofReal_one, mul_one_div]
  rfl

/-- A density that a real Möbius map carries to itself with the Jacobian is invariant in the
chart. -/
theorem chartDensity_smul_eq (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) {M : SL(2, ℝ)}
    {τ : ℍ} {S : ℂ → ℂ}
    (hS : DifferentiableAt ℂ S (h τ)) (heq : ∀ σ : ℍ, h ↑(M • σ) = S (h σ))
    (hg : ENNReal.ofReal (normSq (deriv S (h τ))) * g (S (h τ)) = g (h τ)) :
    chartDensity h g (M • τ) = chartDensity h g τ := by
  set A : GL (Fin 2) ℝ := (M : GL (Fin 2) ℝ) with hA
  have hchain : deriv S (h τ) * deriv h τ = deriv h ↑(A • τ) / UpperHalfPlane.denom A τ ^ 2 :=
    deriv_chart_smul hh hS heq
  have hn : normSq (deriv S (h τ)) * normSq (deriv h τ)
      = normSq (deriv h ↑(A • τ)) / normSq (UpperHalfPlane.denom A τ) ^ 2 := by
    rw [← map_mul, hchain, map_div₀, map_pow]
  have him : (A • τ).im = τ.im / normSq (UpperHalfPlane.denom A τ) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hA]
    simp
  have hpos : normSq (UpperHalfPlane.denom A τ) ≠ 0 := by simp [UpperHalfPlane.denom_ne_zero A τ]
  show chartDensity h g (A • τ) = _
  simp only [chartDensity, him, show h ↑(A • τ) = S (h τ) from heq τ]
  rw [← hg, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (normSq_nonneg _))]
  congr 2
  rw [eq_div_iff (pow_ne_zero 2 hpos)] at hn
  field_simp
  linear_combination -hn

/-- **An almost invariant density made invariant.**  A density on a tiled domain which each map
carries to itself almost everywhere is almost everywhere one that every map carries to itself
everywhere. -/
theorem exists_invariant_density [Countable Γ] (htile : IsTiling T V D) (hg : Measurable g)
    (hinv : ∀ a, ∀ᵐ z, z ∈ V → ENNReal.ofReal (normSq (deriv (T a) z)) * g (T a z) = g z) :
    ∃ g' : ℂ → ℝ≥0∞, Measurable g' ∧ g' =ᵐ[volume] g ∧
      ∀ a, ∀ z ∈ V, ENNReal.ofReal (normSq (deriv (T a) z)) * g' (T a z) = g' z := by
  classical
  obtain ⟨N₀, hsub, hN₀m, hN₀⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (ae_all_iff.2 hinv))
  set N := ⋃ b, T b '' (N₀ ∩ V)
  have hNm : MeasurableSet N := MeasurableSet.iUnion fun b =>
    htile.measurableSet_image b (hN₀m.inter htile.isOpen.measurableSet) inter_subset_right
  have hN : volume N = 0 := measure_iUnion_null fun b =>
    htile.isHolomorphicAction.volume_image_eq_zero b inter_subset_right
      (measure_mono_null inter_subset_left hN₀)
  refine ⟨Nᶜ.indicator g, hg.indicator hNm.compl, ?_, fun a z hz => ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with z hz
    exact indicator_of_mem hz g
  by_cases hzN : z ∈ N
  · obtain ⟨b, w, hw, hwz⟩ := mem_iUnion.1 hzN
    have : T a z ∈ N :=
      mem_iUnion.2 ⟨a * b, w, hw, by rw [htile.map_mul a b w hw.2, hwz]⟩
    simp [indicator, hzN, this]
  · have haz : T a z ∉ N := fun hc => by
      obtain ⟨b, w, hw, hwz⟩ := mem_iUnion.1 hc
      exact hzN (mem_iUnion.2 ⟨a⁻¹ * b, w, hw, by
        rw [htile.map_mul _ b w hw.2, hwz, htile.map_inv a hz]⟩)
    have hz₀ : z ∉ N₀ := fun hc =>
      hzN (mem_iUnion.2 ⟨1, z, ⟨hc, hz⟩, htile.map_one z hz⟩)
    rw [indicator_of_mem (show T a z ∈ Nᶜ from haz), indicator_of_mem (show z ∈ Nᶜ from hzN)]
    exact not_not.1 (fun hne => hz₀ (hsub fun hall => hne (hall a hz)))

/-- **The model in the half-plane.**  A differential on a tiled domain is, in the chart, a
differential on the half-plane whose density is invariant and has the same masses. -/
theorem exists_chartModel [Countable Γ] (htile : IsTiling T V D)
    (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hinj : InjOn h {z : ℂ | 0 < z.im})
    (himage : h '' {z : ℂ | 0 < z.im} = V) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ V) :
    ∃ (_ : MulAction Γ ℍ) (_ : IsIsometricSMul Γ ℍ) (_ : SMulInvariantMeasure Γ ℍ volume)
      (ψ : ℂ → ℂ),
      (∀ (a : Γ) (τ : ℍ), h ↑(a • τ) = T a (h τ)) ∧
      IsFundamentalDomain Γ ((fun τ : ℍ => h τ) ⁻¹' D) (volume : Measure ℍ) ∧
      DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im} ∧ Measurable ψ ∧
      (∀ τ : ℍ, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ = chartDensity h (‖φ ·‖ₑ) τ) ∧
      (∀ u : ℂ → ℝ≥0∞,
        (∀ a, ∀ z ∈ V, ENNReal.ofReal (normSq (deriv (T a) z)) * u (T a z) = u z) →
        ∀ (a : Γ) (τ : ℍ), chartDensity h u (a • τ) = chartDensity h u τ) ∧
      ∀ B : Set ℍ, MeasurableSet B →
        ∫⁻ τ in (fun τ : ℍ => h τ) ⁻¹' D ∩ B, chartDensity h (‖φ ·‖ₑ) τ =
          ∫⁻ z in (fun τ : ℍ => h τ) '' B ∩ D, ‖φ z‖ₑ := by
  classical
  obtain ⟨A, iso, hinvm, hM, hsmul, hdom⟩ := exists_chartAction hh hinj himage htile
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hmaps : MapsTo h {z : ℂ | 0 < z.im} V := fun z hz => himage ▸ mem_image_of_mem h hz
  set φ' : ℂ → ℂ := V.piecewise φ 0
  have hφ'm : Measurable φ' :=
    hφ.continuousOn.measurable_piecewise continuousOn_const htile.isOpen.measurableSet
  have hφ' : ∀ z ∈ V, φ' z = φ z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  set ψ : ℂ → ℂ := {z : ℂ | 0 < z.im}.piecewise (pullback h φ) 0
  have hψd : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im} :=
    ((hφ.comp hh hmaps).mul ((hh.deriv hopen).pow 2)).congr fun z hz =>
      piecewise_eq_of_mem _ _ _ hz
  have hψm : Measurable ψ := (hψd.continuousOn.congr fun z hz =>
      (piecewise_eq_of_mem _ _ _ hz).symm).measurable_piecewise continuousOn_const
    hopen.measurableSet
  refine ⟨A, iso, hinvm, ψ, hsmul, hdom, hψd, hψm, fun τ => ?_, fun u hu a τ => ?_,
    fun B hB => ?_⟩
  · simp only [ψ, chartDensity,
      piecewise_eq_of_mem _ _ _ (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos), pullback,
      enorm_mul, enorm_pow]
    rw [mul_comm ‖φ (h τ)‖ₑ, normSq_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · obtain ⟨M, hMa⟩ := hM a
    rw [hMa]
    exact chartDensity_smul_eq hh
      ((htile.differentiableOn a).differentiableAt (htile.isOpen.mem_nhds (hmaps τ.im_pos)))
      (fun σ => by rw [← hMa, hsmul]) (hu a _ (hmaps τ.im_pos))
  · have hm := ((continuous_chart hh).measurable htile.measurableSet).inter hB
    rw [inter_comm _ D, ← image_preimage_inter]
    have hc : ∀ τ : ℍ, chartDensity h (‖φ ·‖ₑ) τ = chartDensity h (‖φ' ·‖ₑ) τ := fun τ => by
      simp only [chartDensity, hφ' _ (hmaps τ.im_pos)]
    rw [lintegral_congr hc, setLIntegral_chartDensity hh hinj hφ'm.enorm hm]
    refine setLIntegral_congr_fun (hm.image_of_continuousOn_injOn
      (continuous_chart hh).continuousOn fun σ _ σ' _ e =>
        UpperHalfPlane.ext (hinj σ.im_pos σ'.im_pos e)) fun z hz => ?_
    obtain ⟨σ, -, rfl⟩ := hz
    simp only [hφ' _ (hmaps σ.im_pos)]

/-- **Typical points of a differential on a tiled domain.**  For each radius and each `κ` there is
`C` such that, for a holomorphic differential of mass at most one on a tile and an invariant
density of integral at most `η` there, all but `κ` of the mass is at points about which, in the
chart, the differential is bounded by `C` times its value and the density by `C η` times it. -/
theorem exists_typical_chart (R : ℝ) {κ : ℝ≥0} (hκ : κ ≠ 0) :
    ∃ C : ℝ≥0, ∀ (Γ : Type*) [Group Γ] [Countable Γ] (T : Γ → ℂ → ℂ) (V D : Set ℂ)
      (h φ : ℂ → ℂ) (g : ℂ → ℝ≥0∞) (η : ℝ≥0),
      IsTiling T V D → DifferentiableOn ℂ h {z : ℂ | 0 < z.im} → InjOn h {z : ℂ | 0 < z.im} →
      h '' {z : ℂ | 0 < z.im} = V →
      DifferentiableOn ℂ φ V → (∀ a, ∀ z ∈ V, pullback (T a) φ z = φ z) →
      ∫⁻ z in D, ‖φ z‖ₑ ≤ 1 → Measurable g →
      (∀ a, ∀ z ∈ V, ENNReal.ofReal (normSq (deriv (T a) z)) * g (T a z) = g z) →
      ∫⁻ z in D, g z ≤ η →
      ∃ B : Set ℍ, MeasurableSet B ∧
        ∫⁻ z in (fun τ : ℍ => h τ) '' B ∩ D, ‖φ z‖ₑ ≤ κ ∧
        ∀ τ ∉ B, φ (h τ) ≠ 0 ∧
          (∀ σ ∈ ball τ R, chartDensity h (‖φ ·‖ₑ) σ ≤ C * chartDensity h (‖φ ·‖ₑ) τ) ∧
          ∫⁻ z in (fun σ : ℍ => h σ) '' ball τ R, g z ≤
            (C * η : ℝ≥0) * chartDensity h (‖φ ·‖ₑ) τ := by
  obtain ⟨C, hC⟩ := exists_typical R hκ
  refine ⟨C, fun Γ _ _ T V D h φ g η htile hh hinj himage hφ hφT hφ1 hg hgT hgη => ?_⟩
  obtain ⟨A, iso, hinvm, ψ, -, hdom, hψd, hψm, hψc, hinv, hmass⟩ :=
    exists_chartModel htile hh hinj himage hφ
  have hφinv : ∀ a, ∀ z ∈ V,
      ENNReal.ofReal (normSq (deriv (T a) z)) * ‖φ (T a z)‖ₑ = ‖φ z‖ₑ := fun a z hz => by
    rw [← hφT a z hz, enorm_pullback]
  have hDimg : (fun τ : ℍ => h τ) '' ((fun τ : ℍ => h τ) ⁻¹' D) = D := by
    refine image_preimage_eq_of_subset fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := himage ▸ htile.subset hz
    exact ⟨⟨w, hw⟩, rfl⟩
  have hDm := (continuous_chart hh).measurable htile.measurableSet
  have hφD : ∫⁻ τ in (fun τ : ℍ => h τ) ⁻¹' D, chartDensity h (‖φ ·‖ₑ) τ = ∫⁻ z in D, ‖φ z‖ₑ := by
    have := hmass univ MeasurableSet.univ
    rwa [inter_univ, inter_eq_right.2] at this
    exact hDimg.symm.subset.trans (image_mono (subset_univ _))
  obtain ⟨B, hBm, -, hBκ, hgood⟩ := hC Γ _ ψ (chartDensity h g) η hdom hψd hψm
    (fun a τ => by rw [hψc, hψc, hinv _ hφinv])
    (by simpa only [hψc, hφD] using hφ1)
    (measurable_chartDensity hh hg) (hinv _ hgT)
    (by rwa [setLIntegral_chartDensity hh hinj hg hDm, hDimg])
  refine ⟨B, hBm, ?_, fun τ hτ => ?_⟩
  · rw [← hmass B hBm]
    simpa only [hψc] using hBκ
  · obtain ⟨hne, hsup, hint⟩ := hgood τ hτ
    refine ⟨fun h0 => hne ?_, fun σ hσ => ?_, ?_⟩
    · have := hψc τ
      simpa [chartDensity, h0, τ.im_ne_zero, τ.im_pos] using this
    · simpa only [hψc] using hsup σ hσ
    · rw [← setLIntegral_chartDensity hh hinj hg measurableSet_ball]
      simpa only [hψc] using hint

end Kleinian.Gluing
