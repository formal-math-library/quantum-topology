/-
Coefficients on a quasidisc seen on the upper half plane.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.Theta
import Canon.Lemmas.Kleinian.Teichmueller.Component
import Canon.Lemmas.Kleinian.Teichmueller.Replace
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism

/-!
# Quasidiscs

A chart of a quasidisc `U` of the plane is a Möbius transformation after a normalised
quasiconformal map that is conformal on the upper half plane and carries it onto `U`.  Coefficients
on `U` and their pairings with holomorphic functions are seen on the upper half plane, and if two
of them have there solutions that agree below, their solutions agree outside `U`.  Any two charts
of quasidiscs carried to one another by a Möbius transformation differ by a real one.

## Main definitions

* `Kleinian.Teichmueller.QuasidiscChart U`: a chart.
* `Kleinian.Teichmueller.QuasidiscChart.pull c μ`: the coefficient on the upper half plane.

## Main results

* `Kleinian.Teichmueller.QuasidiscChart.eqOn_compl`: agreement outside the quasidisc.
* `Kleinian.Teichmueller.QuasidiscChart.setIntegral_pull_eq`: pairings.
* `Kleinian.Teichmueller.QuasidiscChart.exists_transition`: the change of chart.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation
open scoped ComplexConjugate MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Teichmueller

/-- A holomorphic automorphism of the upper half plane is a real Möbius transformation. -/
theorem exists_moebiusMap_eq_of_inverse {f f' : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (hf' : DifferentiableOn ℂ f' {z | 0 < z.im})
    (hm : MapsTo f {z | 0 < z.im} {z | 0 < z.im}) (hm' : MapsTo f' {z | 0 < z.im} {z | 0 < z.im})
    (h : LeftInvOn f' f {z | 0 < z.im}) (h' : LeftInvOn f f' {z | 0 < z.im}) :
    ∃ g : SL(2, ℂ), (∀ i j, conj (g i j) = g i j) ∧
      ∀ z : ℂ, 0 < z.im → g 1 0 * z + g 1 1 ≠ 0 ∧ moebiusMap g z = f z := by
  let G : UpperHalfPlane ≃ UpperHalfPlane :=
    { toFun := fun z => ⟨f z, hm z.im_pos⟩
      invFun := fun z => ⟨f' z, hm' z.im_pos⟩
      left_inv := fun z => UpperHalfPlane.ext (h z.im_pos)
      right_inv := fun z => UpperHalfPlane.ext (h' z.im_pos) }
  have hev : ∀ z ∈ {z : ℂ | 0 < z.im}, ((UpperHalfPlane.ofComplex z : UpperHalfPlane) : ℂ) = z :=
    fun z hz => by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  obtain ⟨A, hA⟩ := Uniformisation.exists_smul_eq_of_differentiableOn G
    (hf.congr fun z hz => show f _ = _ by rw [hev z hz])
    (hf'.congr fun z hz => show f' _ = _ by rw [hev z hz])
  refine ⟨Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) A, fun i j => by simp, fun z hz => ?_⟩
  have hne := UpperHalfPlane.denom_ne_zero (A : GL (Fin 2) ℝ) ⟨z, hz⟩
  have e := congrArg (fun w : UpperHalfPlane => (w : ℂ)) (hA ⟨z, hz⟩)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at e
  refine ⟨?_, ?_⟩
  · simpa [UpperHalfPlane.denom] using hne
  · simpa [G, moebiusMap] using e.symm

/-- A Möbius pullback is the pullback by the map of the plane. -/
theorem beltramiPullback_eq_pullbackCoefficient {g : SL(2, ℂ)} {μ : ℂ → ℂ} {z : ℂ}
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    beltramiPullback g μ z = pullbackCoefficient (moebiusMap g) μ z := by
  rw [beltramiPullback, pullbackCoefficient, (hasDerivAt_moebiusMap hz).deriv]

/-- Pullbacks compose. -/
theorem pullbackCoefficient_comp {f g : ℂ → ℂ} {μ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (g z)) (hg : DifferentiableAt ℂ g z) :
    pullbackCoefficient (f ∘ g) μ z = pullbackCoefficient g (pullbackCoefficient f μ) z := by
  simp only [pullbackCoefficient, comp_apply, deriv_comp z hf hg, map_mul]
  ring

/-- Pulling back is local in the map. -/
theorem pullbackCoefficient_congr {f g : ℂ → ℂ} {μ : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    pullbackCoefficient f μ z = pullbackCoefficient g μ z := by
  rw [pullbackCoefficient, pullbackCoefficient, h.deriv_eq, h.eq_of_nhds]

/-- Pulling back does not increase lengths. -/
theorem norm_pullbackCoefficient_le (f : ℂ → ℂ) (μ : ℂ → ℂ) (z : ℂ) :
    ‖pullbackCoefficient f μ z‖ ≤ ‖μ (f z)‖ := by
  rw [pullbackCoefficient, norm_mul, norm_div, norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)

/-- A chart of the quasidisc `U`. -/
structure QuasidiscChart (U : Set ℂ) where
  /-- The bound of the dilatation. -/
  bound : ℝ
  /-- The quasiconformal map. -/
  map : ℂ ≃ₜ ℂ
  /-- The Möbius transformation. -/
  moebius : SL(2, ℂ)
  bound_nonneg : 0 ≤ bound
  bound_lt_one : bound < 1
  isNormalisedQC : IsNormalisedQC bound map
  differentiableOn : DifferentiableOn ℂ map {z | 0 < z.im}
  denom_ne_zero : ∀ z : ℂ, 0 < z.im → moebius 1 0 * map z + moebius 1 1 ≠ 0
  image_eq : (fun z => moebiusMap moebius (map z)) '' {z | 0 < z.im} = U

namespace QuasidiscChart

variable {U U' : Set ℂ} (c : QuasidiscChart U) {μ μ' : ℂ → ℂ} {k : ℝ}

/-- The chart as a map of the upper half plane onto the quasidisc. -/
def toFun (z : ℂ) : ℂ := moebiusMap c.moebius (c.map z)

/-- Its inverse. -/
def invFun (w : ℂ) : ℂ := c.map.symm (moebiusMap c.moebius⁻¹ w)

/-- The chart maps the upper half plane into the quasidisc. -/
theorem mapsTo : MapsTo c.toFun {z | 0 < z.im} U := fun _ hz =>
  c.image_eq.subset (mem_image_of_mem _ hz)

/-- The inverse undoes the chart. -/
theorem leftInvOn : LeftInvOn c.invFun c.toFun {z | 0 < z.im} := fun z hz => by
  simp [invFun, toFun, (moebiusMap_inv_apply (c.denom_ne_zero z hz)).2]

/-- The inverse maps the quasidisc into the upper half plane. -/
theorem mapsTo_invFun : MapsTo c.invFun U {z | 0 < z.im} := fun w hw => by
  obtain ⟨z, hz, rfl⟩ := c.image_eq.symm ▸ hw
  change 0 < (c.invFun (c.toFun z)).im
  rwa [c.leftInvOn hz]

/-- The chart undoes the inverse. -/
theorem rightInvOn : LeftInvOn c.toFun c.invFun U := fun w hw => by
  obtain ⟨z, hz, rfl⟩ := c.image_eq.symm ▸ hw
  change c.toFun (c.invFun (c.toFun z)) = c.toFun z
  rw [c.leftInvOn hz]

/-- The chart is holomorphic. -/
theorem differentiableOn_toFun : DifferentiableOn ℂ c.toFun {z | 0 < z.im} := fun z hz =>
  (differentiableAt_moebiusMap (c.denom_ne_zero z hz)).comp_differentiableWithinAt z
    (c.differentiableOn z hz)

/-- The chart is injective. -/
theorem injOn_toFun : InjOn c.toFun {z | 0 < z.im} := c.leftInvOn.injOn

/-- The derivative of the chart does not vanish. -/
theorem deriv_toFun_ne_zero {z : ℂ} (hz : 0 < z.im) : deriv c.toFun z ≠ 0 :=
  deriv_ne_zero_of_injOn (isOpen_lt continuous_const continuous_im) c.differentiableOn_toFun
    c.injOn_toFun hz

/-- The pole of the inverse Möbius transformation is off the quasidisc. -/
theorem denom_inv_ne_zero {w : ℂ} (hw : w ∈ U) :
    c.moebius⁻¹ 1 0 * w + c.moebius⁻¹ 1 1 ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := c.image_eq.symm ▸ hw
  exact (moebiusMap_inv_apply (c.denom_ne_zero z hz)).1

include c in
/-- A quasidisc is open. -/
theorem isOpen : IsOpen U := by
  have h : U = {w | c.moebius⁻¹ 1 0 * w + c.moebius⁻¹ 1 1 ≠ 0} ∩
      moebiusMap c.moebius⁻¹ ⁻¹' (c.map '' {z | 0 < z.im}) := by
    refine subset_antisymm (fun w hw => ⟨c.denom_inv_ne_zero hw, c.invFun w, c.mapsTo_invFun hw,
      c.map.apply_symm_apply _⟩) fun w ⟨hw, z, hz, e⟩ => ?_
    have := (moebiusMap_inv_apply hw).2
    rw [inv_inv, ← e] at this
    exact c.image_eq ▸ ⟨z, hz, this⟩
  rw [h]
  refine ContinuousOn.isOpen_inter_preimage
    (fun w hw => (differentiableAt_moebiusMap hw).continuousAt.continuousWithinAt)
    (isOpen_ne_fun (by fun_prop) continuous_const)
    (c.map.isOpenMap _ (isOpen_lt continuous_const continuous_im))

include c in
/-- A quasidisc is connected. -/
theorem isPreconnected : IsPreconnected U := by
  refine (congrArg IsPreconnected c.image_eq).mp ?_
  exact (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected.image c.toFun
    c.differentiableOn_toFun.continuousOn

/-- The inverse is holomorphic. -/
theorem differentiableOn_invFun : DifferentiableOn ℂ c.invFun U := fun w hw => by
  obtain ⟨z, hz, rfl⟩ := c.image_eq.symm ▸ hw
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hd : HasDerivAt c.map.symm (deriv c.map z)⁻¹ (c.map z) := by
    refine HasDerivAt.of_local_left_inverse c.map.symm.continuous.continuousAt ?_
      (deriv_ne_zero_of_injOn hH c.differentiableOn c.map.injective.injOn hz)
      (Eventually.of_forall c.map.apply_symm_apply)
    rw [c.map.symm_apply_apply]
    exact (c.differentiableOn.differentiableAt (hH.mem_nhds hz)).hasDerivAt
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.comp _ ?_
    (differentiableAt_moebiusMap (c.denom_inv_ne_zero hw)))
  rw [(moebiusMap_inv_apply (c.denom_ne_zero z hz)).2]
  exact hd.differentiableAt

/-- What holds almost everywhere holds at almost every point seen by the chart. -/
theorem ae_comp_toFun {P : ℂ → Prop} (h : ∀ᵐ w, P w) : ∀ᵐ z, P (c.toFun z) :=
  (c.isNormalisedQC.quasiMeasurePreserving c.bound_nonneg c.bound_lt_one).ae
    (ae_comp_moebiusMap c.moebius h)

/-- The coefficient on the upper half plane. -/
def pull (μ : ℂ → ℂ) : ℂ → ℂ :=
  {z : ℂ | 0 < z.im}.indicator (pullbackCoefficient c.toFun μ)

/-- The coefficient on the upper half plane keeps the bound. -/
theorem ae_norm_pull_le (h₀ : 0 ≤ k) (hb : ∀ᵐ w, ‖μ w‖ ≤ k) : ∀ᵐ z, ‖c.pull μ z‖ ≤ k := by
  filter_upwards [c.ae_comp_toFun hb] with z hz
  by_cases h : z ∈ {z : ℂ | 0 < z.im}
  · rw [pull, indicator_of_mem h]
    exact (norm_pullbackCoefficient_le _ _ _).trans hz
  · simp [pull, indicator_of_notMem h, h₀]

/-- The coefficient on the upper half plane is zero below. -/
theorem pull_eq_zero {z : ℂ} (hz : z.im ≤ 0) : c.pull μ z = 0 :=
  indicator_of_notMem (s := {z : ℂ | 0 < z.im}) hz.not_gt _

/-- The coefficient on the upper half plane is measurable. -/
theorem aestronglyMeasurable_pull (hm : AEStronglyMeasurable μ volume) :
    AEStronglyMeasurable (c.pull μ) volume := by
  obtain ⟨μ₀, hμ₀, he⟩ := hm
  have hH : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const measurable_im
  have hmeas : Measurable c.toFun := by
    unfold toFun
    simp only [moebiusMap]
    fun_prop
  refine ⟨c.pull μ₀, ((hμ₀.measurable.comp hmeas).mul ((continuous_conj.measurable.comp
    (measurable_deriv _)).div (measurable_deriv _))).stronglyMeasurable.indicator hH, ?_⟩
  filter_upwards [c.ae_comp_toFun he] with z hz
  simp only [pull, Set.indicator_apply, pullbackCoefficient, hz]

/-- **Pairings.**  Equal pairings with the integrable holomorphic functions of the quasidisc are
equal pairings on the upper half plane. -/
theorem setIntegral_pull_eq (h : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → IntegrableOn g U →
      ∫ w in U, μ w * g w = ∫ w in U, μ' w * g w)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (hi : IntegrableOn f {z | 0 < z.im}) :
    ∫ z in {z : ℂ | 0 < z.im}, c.pull μ z * f z =
      ∫ z in {z : ℂ | 0 < z.im}, c.pull μ' z * f z := by
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set g := PoincareSeries.pullback c.invFun f
  have hg : DifferentiableOn ℂ g U :=
    (hf.comp c.differentiableOn_invFun c.mapsTo_invFun).mul
      ((c.differentiableOn_invFun.deriv c.isOpen).pow 2)
  have hder : ∀ z : ℂ, 0 < z.im → g (c.toFun z) * deriv c.toFun z ^ 2 = f z := fun z hz => by
    have hev : (c.invFun ∘ c.toFun) =ᶠ[𝓝 z] id :=
      (hH.eventually_mem hz).mono fun u hu => c.leftInvOn hu
    have hd := hev.deriv_eq
    rw [deriv_id, deriv_comp z (c.differentiableOn_invFun.differentiableAt
      (c.isOpen.mem_nhds (c.mapsTo hz))) (c.differentiableOn_toFun.differentiableAt
        (hH.mem_nhds hz))] at hd
    simp only [g, PoincareSeries.pullback, c.leftInvOn hz]
    rw [mul_assoc, ← mul_pow, hd, one_pow, mul_one]
  have hgi : IntegrableOn g U := by
    have himg : c.toFun '' {z | 0 < z.im} = U := c.image_eq
    rw [← himg, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hH.measurableSet
      (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv c.toFun z)).restrictScalars ℝ)
      (fun z hz => ((c.differentiableOn_toFun.differentiableAt
        (hH.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      c.injOn_toFun]
    refine (Integrable.bdd_mul hi
      ((continuous_conj.measurable.comp (measurable_deriv c.toFun)).div
        (measurable_deriv c.toFun)).aestronglyMeasurable.restrict (c := 1)
      (ae_of_all _ fun z => ?_)).congr ?_
    · simp [div_self_le_one]
    filter_upwards [ae_restrict_mem hH.measurableSet] with z hz
    have hdet : |((ContinuousLinearMap.toSpanSingleton ℂ (deriv c.toFun z)).restrictScalars ℝ).det|
        = Complex.normSq (deriv c.toFun z) := by
      simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
        Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]
    rw [hdet, Complex.real_smul, Complex.normSq_eq_conj_mul_self, ← hder z hz]
    simp only [Pi.div_apply, comp_apply]
    field_simp [c.deriv_toFun_ne_zero hz]
  have key : ∀ τ : ℂ → ℂ, ∫ w in U, τ w * g w = ∫ z in {z : ℂ | 0 < z.im}, c.pull τ z * f z := by
    intro τ
    have himg : c.toFun '' {z | 0 < z.im} = U := c.image_eq
    refine (congrArg (fun s => ∫ w in s, τ w * g w) himg).symm.trans ?_
    rw [PoincareSeries.setIntegral_image_complex hH c.differentiableOn_toFun c.injOn_toFun
      hH.measurableSet Subset.rfl]
    refine setIntegral_congr_fun hH.measurableSet fun z hz => ?_
    rw [pull, indicator_of_mem hz, pullbackCoefficient, ← hder z hz,
      Complex.normSq_eq_conj_mul_self]
    field_simp [c.deriv_toFun_ne_zero hz]
  rw [← key, ← key]
  exact h g hg hgi

/-- **Agreement outside the quasidisc.**  If the coefficients on the upper half plane have
solutions agreeing below, the solutions of the coefficients cut off to `U` agree outside `U`. -/
theorem eqOn_compl (h0U : (0 : ℂ) ∉ U) (h1U : (1 : ℂ) ∉ U) (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hm : AEStronglyMeasurable μ volume) (hb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hm' : AEStronglyMeasurable μ' volume) (hb' : ∀ᵐ z, ‖μ' z‖ ≤ k)
    {f f' : ℂ ≃ₜ ℂ} {a a' : ℂ → ℂ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : HasWeakWirtinger f a fun z => c.pull μ z * a z)
    (hf0' : f' 0 = 0) (hf1' : f' 1 = 1) (hf' : HasWeakWirtinger f' a' fun z => c.pull μ' z * a' z)
    (heq : EqOn f f' {z | z.im ≤ 0})
    {P P' : ℂ ≃ₜ ℂ} {r r' : ℂ → ℂ}
    (P0 : P 0 = 0) (P1 : P 1 = 1) (hP : HasWeakWirtinger P r fun z => U.indicator μ z * r z)
    (P0' : P' 0 = 0) (P1' : P' 1 = 1)
    (hP' : HasWeakWirtinger P' r' fun z => U.indicator μ' z * r' z) :
    EqOn P P' Uᶜ := by
  have hUm := c.isOpen.measurableSet
  have hind : ∀ {τ : ℂ → ℂ}, (∀ᵐ z, ‖τ z‖ ≤ k) → ∀ᵐ z, ‖U.indicator τ z‖ ≤ k := fun hτ =>
    hτ.mono fun z hz => by by_cases h : z ∈ U <;> simp [h, hz, h₀]
  have hbm : ∀ {τ : ℂ → ℂ}, (∀ᵐ z, ‖τ z‖ ≤ k) →
      ∀ᵐ z, ‖beltramiPullback c.moebius (U.indicator τ) z‖ ≤ k := fun hτ =>
    (ae_comp_moebiusMap _ (hind hτ)).mono fun z hz => norm_beltramiPullback_le z h₀ hz
  have hmm : ∀ {τ : ℂ → ℂ}, AEStronglyMeasurable τ volume →
      AEStronglyMeasurable (beltramiPullback c.moebius (U.indicator τ)) volume := fun hτ =>
    aestronglyMeasurable_beltramiPullback _ (hτ.indicator hUm)
  have hzero : ∀ τ : ℂ → ℂ, ∀ᵐ z, z ∉ c.map '' {z | 0 < z.im} →
      beltramiPullback c.moebius (U.indicator τ) z = 0 := fun τ =>
    (ae_denom_ne_zero c.moebius).mono fun z hden hz => by
      rw [beltramiPullback, indicator_of_notMem, zero_mul]
      intro hmem
      refine hz ⟨c.invFun (moebiusMap c.moebius z), c.mapsTo_invFun hmem, ?_⟩
      simp [invFun, (moebiusMap_inv_apply hden).2]
  have hpull : ∀ τ : ℂ → ℂ, ∀ z : ℂ, 0 < z.im →
      c.pull τ z = pullbackCoefficient c.map (beltramiPullback c.moebius (U.indicator τ)) z :=
    fun τ z hz => by
      have hden := c.denom_ne_zero z hz
      rw [pull, indicator_of_mem (show z ∈ {z : ℂ | 0 < z.im} from hz)]
      change pullbackCoefficient (moebiusMap c.moebius ∘ c.map) τ z = _
      rw [pullbackCoefficient_comp (differentiableAt_moebiusMap hden)
        (c.differentiableOn.differentiableAt
          ((isOpen_lt continuous_const continuous_im).mem_nhds hz))]
      simp only [pullbackCoefficient]
      rw [beltramiPullback, (hasDerivAt_moebiusMap hden).deriv]
      rw [indicator_of_mem (show moebiusMap c.moebius (c.map z) ∈ U from c.mapsTo hz)]
  set K := max k c.bound
  have hkK : k ≤ K := le_max_left _ _
  have hK1 : K < 1 := max_lt h₁ c.bound_lt_one
  obtain ⟨G, b, G0, G1, hG⟩ := exists_solution h₀ h₁ (hmm hm) (hbm hb)
  obtain ⟨G', b', G0', G1', hG'⟩ := exists_solution h₀ h₁ (hmm hm') (hbm hb')
  have heq' : EqOn G G' (c.map '' {z | 0 < z.im})ᶜ :=
    eqOn_compl_image_of_eqOn (h₀.trans hkK) hK1 (c.isNormalisedQC.mono (le_max_right _ _))
      c.differentiableOn (hmm hm) ((hbm hb).mono fun z hz => hz.trans hkK) (hzero μ)
      (hmm hm') ((hbm hb').mono fun z hz => hz.trans hkK) (hzero μ') G0 G1 hG G0' G1' hG'
      (c.aestronglyMeasurable_pull hm) ((c.ae_norm_pull_le h₀ hb).mono fun z hz => hz.trans hkK)
      (ae_of_all _ (hpull μ)) (c.aestronglyMeasurable_pull hm')
      ((c.ae_norm_pull_le h₀ hb').mono fun z hz => hz.trans hkK) (ae_of_all _ (hpull μ'))
      hf0 hf1 hf hf0' hf1' hf' heq
  refine eqOn_compl_of_eqOn_pullback h₀ h₁ (V := c.map '' {z | 0 < z.im}) ?_ h0U h1U
    (hm.indicator hUm) (hind hb) (hm'.indicator hUm) (hind hb') P0 P1 hP P0' P1' hP'
    G0 G1 hG G0' G1' hG' heq'
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨c.toFun z, c.mapsTo hz, (moebiusAtInfinity_coe_of_ne (c.denom_ne_zero z hz)).symm⟩

/-- **Change of chart.**  A Möbius transformation carrying one quasidisc onto another is a real
one in the charts. -/
theorem exists_transition (c' : QuasidiscChart U') {g : SL(2, ℂ)}
    (hg : ∀ w ∈ U, g 1 0 * w + g 1 1 ≠ 0 ∧ moebiusMap g w ∈ U')
    (hg' : ∀ w ∈ U', g⁻¹ 1 0 * w + g⁻¹ 1 1 ≠ 0 ∧ moebiusMap g⁻¹ w ∈ U) :
    ∃ h : SL(2, ℂ), (∀ i j, conj (h i j) = h i j) ∧ ∀ z : ℂ, 0 < z.im →
      h 1 0 * z + h 1 1 ≠ 0 ∧ 0 < (moebiusMap h z).im ∧
        c'.toFun (moebiusMap h z) = moebiusMap g (c.toFun z) := by
  have hm : MapsTo (fun z => c'.invFun (moebiusMap g (c.toFun z))) {z | 0 < z.im} {z | 0 < z.im} :=
    fun z hz => c'.mapsTo_invFun (hg _ (c.mapsTo hz)).2
  obtain ⟨h, hreal, hh⟩ := exists_moebiusMap_eq_of_inverse
    (f := fun z => c'.invFun (moebiusMap g (c.toFun z)))
    (f' := fun z => c.invFun (moebiusMap g⁻¹ (c'.toFun z)))
    (fun z hz => (DifferentiableAt.comp (g := c'.invFun) z
      (c'.differentiableOn_invFun.differentiableAt
      (c'.isOpen.mem_nhds (hg _ (c.mapsTo hz)).2))
        ((differentiableAt_moebiusMap (hg _ (c.mapsTo hz)).1).comp z
          (c.differentiableOn_toFun.differentiableAt
            ((isOpen_lt continuous_const continuous_im).mem_nhds hz)))).differentiableWithinAt)
    (fun z hz => (DifferentiableAt.comp (g := c.invFun) z
      (c.differentiableOn_invFun.differentiableAt
      (c.isOpen.mem_nhds (hg' _ (c'.mapsTo hz)).2))
        ((differentiableAt_moebiusMap (hg' _ (c'.mapsTo hz)).1).comp z
          (c'.differentiableOn_toFun.differentiableAt
            ((isOpen_lt continuous_const continuous_im).mem_nhds hz)))).differentiableWithinAt)
    hm (fun z hz => c.mapsTo_invFun (hg' _ (c'.mapsTo hz)).2)
    (fun z hz => by
      simp only [c'.rightInvOn (hg _ (c.mapsTo hz)).2,
        (moebiusMap_inv_apply (hg _ (c.mapsTo hz)).1).2, c.leftInvOn hz])
    (fun z hz => by
      have := (moebiusMap_inv_apply (hg' _ (c'.mapsTo hz)).1).2
      rw [inv_inv] at this
      simp only [c.rightInvOn (hg' _ (c'.mapsTo hz)).2, this, c'.leftInvOn hz])
  refine ⟨h, hreal, fun z hz => ⟨(hh z hz).1, ?_, ?_⟩⟩
  · rw [(hh z hz).2]; exact hm hz
  · rw [(hh z hz).2, c'.rightInvOn (hg _ (c.mapsTo hz)).2]

end QuasidiscChart

end Kleinian.Teichmueller
