/-
Differentials on a disc of one tiled domain carried to a part of another.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.TilingTheta
import Canon.Lemmas.Kleinian.QuadraticDifferential.Invariant
import Canon.Lemmas.Kleinian.Skinning.CosetTheta
import Canon.Lemmas.Port.Topology.InvarianceOfDomain

/-!
# Transfer of differentials

An invariant open part `W` of a tiled domain and a part `X` of a second one are related by a
holomorphic injection `p : X → W` of full image which intertwines their stabilisers.  An invariant
differential of the first domain then pulls back to an automorphic form of the stabiliser of `X`,
with the same mass on a fundamental set, and the coset series of that form is an invariant
differential of the second domain, dual to the pullback of invariant coefficients by `p`.

## Main definitions

* `Kleinian.Gluing.DiscTransfer`: the two parts with the map.
* `Kleinian.Gluing.DiscTransfer.series`: the series of a differential.

## Main results

* `Kleinian.Gluing.DiscTransfer.series_mem`: it is an invariant differential.
* `Kleinian.Gluing.DiscTransfer.mass_pulled`: the mass of the form.
* `Kleinian.Gluing.DiscTransfer.setIntegral_mul_series`: duality.
-/

open MeasureTheory Set Filter Topology Function Complex
open Kleinian.PoincareSeries Kleinian.QuadraticDifferential Kleinian.Skinning
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

variable {G G' : Type*} [Group G] [Group G'] {T : G → ℂ → ℂ} {U F : Set ℂ}
  {T' : G' → ℂ → ℂ} {U' F' : Set ℂ}

/-- Two fundamental sets give one integral of an invariant density. -/
theorem _root_.Kleinian.PoincareSeries.IsTiling.setLIntegral_eq [Countable G] {D : Set ℂ}
    (h : IsTiling T U F) (h' : IsTiling T U D) {f : ℂ → ℝ≥0∞}
    (hf : ∀ a, ∀ z ∈ U, ENNReal.ofReal (normSq (deriv (T a) z)) * f (T a z) = f z) :
    ∫⁻ z in F, f z = ∫⁻ z in D, f z := by
  have key := h.isHolomorphicAction.tsum_lintegral_translate (H := (⊤ : Subgroup G)) (ι := Unit)
    (s := fun _ => 1)
    ⟨fun p q e => Prod.ext (Subtype.ext (by simpa using e)) rfl,
      fun a => ⟨(⟨a, trivial⟩, ()), mul_one a⟩⟩
    h'.measurableSet h'.subset (fun k hk => h'.isWandering k fun e => hk (Subtype.ext e))
    h.measurableSet h.subset h.isWandering (h := f)
    (fun k _ => ae_of_all _ fun z hz => hf _ z hz)
    (by filter_upwards [h'.cover] with z hz hzU _
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hz hzU)
        exact mem_iUnion.2 ⟨⟨a, trivial⟩, ha⟩)
  rw [tsum_eq_single () (fun u hu => absurd (Subsingleton.elim u ()) hu),
    h.isHolomorphicAction.image_one h.subset] at key
  rw [key, setLIntegral_congr (inter_iUnion_ae_eq h'.subset h.cover)]

/-- Two fundamental sets give one pairing of an invariant differential with an invariant
coefficient. -/
theorem _root_.Kleinian.PoincareSeries.IsTiling.setIntegral_mul_eq [Countable G] {D : Set ℂ}
    (h : IsTiling T U F) (h' : IsTiling T U D) {μ φ : ℂ → ℂ}
    (hμ : ∀ a, ∀ᵐ z, z ∈ U → μ (T a z) * conj (deriv (T a) z) = μ z * deriv (T a) z)
    (hφ : ∀ a, ∀ z ∈ U, pullback (T a) φ z = φ z)
    (hiF : IntegrableOn (fun z => μ z * φ z) F) (hiD : IntegrableOn (fun z => μ z * φ z) D) :
    ∫ z in F, μ z * φ z = ∫ z in D, μ z * φ z := by
  have key := h.isHolomorphicAction.hasSum_integral_translate (H := (⊤ : Subgroup G)) (ι := Unit)
    (s := fun _ => 1)
    ⟨fun p q e => Prod.ext (Subtype.ext (by simpa using e)) rfl,
      fun a => ⟨(⟨a, trivial⟩, ()), mul_one a⟩⟩
    h'.measurableSet h'.subset (fun k hk => h'.isWandering k fun e => hk (Subtype.ext e))
    h.measurableSet h.subset h.isWandering (h := fun z => μ z * φ z)
    (fun k _ => (hμ k).mono fun z hz hzU => by
      rw [← hφ k z hzU, pullback, Complex.real_smul, Complex.normSq_eq_conj_mul_self]
      linear_combination (φ (T k z) * deriv (T k) z) * hz hzU)
    (by filter_upwards [h'.cover] with z hz hzU _
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hz hzU)
        exact mem_iUnion.2 ⟨⟨a, trivial⟩, ha⟩)
    hiD (fun _ => by rw [h.isHolomorphicAction.image_one h.subset]; exact hiF)
  rw [h.isHolomorphicAction.image_one h.subset] at key
  rw [(hasSum_unique fun _ : Unit => ∫ z in F, μ z * φ z).unique key,
    setIntegral_congr_set (inter_iUnion_ae_eq h'.subset h.cover)]

/-- An element of a tiling group that is the identity on an open set is the identity. -/
theorem eq_one_of_eqOn [Countable G] (hT : IsTiling T U F) {a : G} {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) (hOU : O ⊆ U)
    (hfix : ∀ z ∈ O, T a z = z) : a = 1 := by
  by_contra ha
  have hnull : ∀ g, volume (O ∩ T g '' F) = 0 := fun g => by
    refine measure_mono_null (fun z hz => ?_)
      (hT.aedisjoint (show a * g ≠ g from fun e => ha (mul_eq_right.1 e)))
    obtain ⟨w, hw, rfl⟩ := hz.2
    exact ⟨⟨w, hw, by rw [hT.map_mul a g w (hT.subset hw)]; exact hfix _ hz.1⟩, hz.2⟩
  refine (hO.measure_pos volume hne).ne' (le_antisymm ?_ zero_le)
  rw [← measure_iUnion_null hnull, ← inter_iUnion]
  refine measure_mono_ae ?_
  filter_upwards [hT.cover] with z hz hzO
  exact ⟨hzO, hz (hOU hzO)⟩

/-- A part of the domain of one tiling mapped onto an invariant part of that of another, with the
stabilisers intertwined, and coset representatives of the stabilisers. -/
structure DiscTransfer (T : G → ℂ → ℂ) (U : Set ℂ) (T' : G' → ℂ → ℂ) (U' : Set ℂ) where
  /-- The part of the first domain. -/
  source : Set ℂ
  /-- The part of the second domain. -/
  target : Set ℂ
  /-- The map. -/
  map : ℂ → ℂ
  /-- The stabiliser of the source. -/
  sourceGroup : Subgroup G
  /-- The stabiliser of the target. -/
  targetGroup : Subgroup G'
  /-- Representatives of the cosets of the stabiliser of the source. -/
  sourceReps : Set G
  /-- Representatives of the cosets of the stabiliser of the target. -/
  targetReps : Set G'
  isComplement_source : Subgroup.IsComplement (sourceGroup : Set G) sourceReps
  isComplement_target : Subgroup.IsComplement (targetGroup : Set G') targetReps
  isOpen_source : IsOpen source
  source_subset : source ⊆ U
  mapsTo_source : ∀ a ∈ sourceGroup, MapsTo (T a) source source
  isOpen_target : IsOpen target
  target_subset : target ⊆ U'
  isOpen_diff : IsOpen (U' \ target)
  mapsTo_target : ∀ b ∈ targetGroup, MapsTo (T' b) target target
  differentiableOn_map : DifferentiableOn ℂ map target
  injOn_map : InjOn map target
  mapsTo_map : MapsTo map target source
  /-- The image is of full measure. -/
  conull : volume (source \ map '' target) = 0
  equivariant : ∀ b ∈ targetGroup, ∃ a ∈ sourceGroup, ∀ w ∈ target, map (T' b w) = T a (map w)
  surjective : ∀ a ∈ sourceGroup, ∃ b ∈ targetGroup, ∀ w ∈ target, map (T' b w) = T a (map w)

namespace DiscTransfer

variable (d : DiscTransfer T U T' U') {φ ψ ν μ : ℂ → ℂ}

/-- The fundamental set of the stabiliser of the source. -/
def sourceSet (F : Set ℂ) : Set ℂ := d.source ∩ ⋃ t ∈ d.sourceReps, T t '' F

/-- The fundamental set of the stabiliser of the target. -/
def targetSet (F' : Set ℂ) : Set ℂ := d.target ∩ ⋃ t ∈ d.targetReps, T' t '' F'

/-- The form on the target. -/
def pulled (φ : ℂ → ℂ) : ℂ → ℂ := d.target.indicator (pullback d.map φ)

/-- The series of a differential. -/
def series (φ : ℂ → ℂ) : ℂ → ℂ :=
  U'.indicator (cosetTheta T' (fun t : d.targetReps => (t : G')) (d.pulled φ))

/-- The form is holomorphic on the second domain. -/
theorem differentiableOn_pulled (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ (d.pulled φ) U' := fun z hz => by
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hzX : z ∈ d.target
  · have hp : DifferentiableOn ℂ (pullback d.map φ) d.target :=
      (hφ.comp d.differentiableOn_map (d.mapsTo_map.mono_right d.source_subset)).mul
        ((d.differentiableOn_map.deriv d.isOpen_target).pow 2)
    refine (hp.differentiableAt (d.isOpen_target.mem_nhds hzX)).congr_of_eventuallyEq ?_
    filter_upwards [d.isOpen_target.mem_nhds hzX] with w hw using indicator_of_mem hw _
  · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [d.isOpen_diff.mem_nhds ⟨hz, hzX⟩] with w hw using indicator_of_notMem hw.2 _

/-- The pullback by the map is automorphic. -/
theorem pullback_pulled (hT' : IsHolomorphicAction T' U') (hT : IsHolomorphicAction T U)
    (hφ : ∀ a, ∀ z ∈ U, pullback (T a) φ z = φ z) {b : G'} (hb : b ∈ d.targetGroup) {z : ℂ}
    (hz : z ∈ d.target) : pullback (T' b) (pullback d.map φ) z = pullback d.map φ z := by
  obtain ⟨a, -, hab⟩ := d.equivariant b hb
  have hpz := d.source_subset (d.mapsTo_map hz)
  have hev : d.map ∘ T' b =ᶠ[𝓝 z] T a ∘ d.map := by
    filter_upwards [d.isOpen_target.mem_nhds hz] with w hw using hab w hw
  have hd : ∀ {w}, w ∈ d.target → DifferentiableAt ℂ d.map w := fun hw =>
    d.differentiableOn_map.differentiableAt (d.isOpen_target.mem_nhds hw)
  have hchain := hev.deriv_eq
  rw [deriv_comp z (hd (d.mapsTo_target b hb hz))
      (hT'.differentiableAt b (d.target_subset hz)),
    deriv_comp z (hT.differentiableAt a hpz) (hd hz)] at hchain
  simp only [pullback]
  rw [mul_assoc, ← mul_pow, hchain, hab z hz, mul_pow, ← mul_assoc]
  congr 1
  exact hφ a _ hpz

variable [Countable G] [Countable G'] (hT : IsTiling T U F) (hT' : IsTiling T' U' F')

omit [Countable G] in
include hT' in
/-- The tiling of the target by its stabiliser. -/
theorem isTiling_target :
    IsTiling (fun b : d.targetGroup => T' b) d.target (d.targetSet F') :=
  isTiling_subgroup hT' d.targetGroup d.isOpen_target d.target_subset d.mapsTo_target
    d.isComplement_target

omit [Countable G'] in
include hT in
/-- The tiling of the source by its stabiliser. -/
theorem isTiling_source :
    IsTiling (fun a : d.sourceGroup => T a) d.source (d.sourceSet F) :=
  isTiling_subgroup hT d.sourceGroup d.isOpen_source d.source_subset d.mapsTo_source
    d.isComplement_source

include hT hT' in
/-- **Fundamental sets correspond.**  The image of the fundamental set of the target is a
fundamental set of the source. -/
theorem isTiling_image :
    IsTiling (fun a : d.sourceGroup => T a) d.source (d.map '' d.targetSet F') := by
  have hX := d.isTiling_target hT'
  have hW := d.isTiling_source hT
  have hsub : d.map '' d.targetSet F' ⊆ d.source :=
    (image_mono hX.subset).trans d.mapsTo_map.image_subset
  have hFm : MeasurableSet (d.map '' d.targetSet F') :=
    hX.measurableSet.image_of_continuousOn_injOn
      (d.differentiableOn_map.continuousOn.mono hX.subset) (d.injOn_map.mono hX.subset)
  have hnullimage : ∀ {S : Set ℂ}, S ⊆ d.target → volume S = 0 → volume (d.map '' S) = 0 :=
    fun {S} hS h0 => addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      ((d.differentiableOn_map.restrictScalars ℝ).mono hS) h0
  have hwander : IsWandering (fun a : d.sourceGroup => T a) (d.map '' d.targetSet F') := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := d.surjective a a.2
    rcases d.target.eq_empty_or_nonempty with he | hne
    · simp [targetSet, he]
    have hb1 : (⟨b, hb⟩ : d.targetGroup) ≠ 1 := fun e => ha (Subtype.ext
      (eq_one_of_eqOn hT (O := d.map '' d.target)
        (Port.isOpen_image_of_continuousOn_injOn d.isOpen_target
          d.differentiableOn_map.continuousOn d.injOn_map)
        (hne.image _) (d.mapsTo_map.image_subset.trans d.source_subset) (by
          rintro _ ⟨w, hw, rfl⟩
          rw [← hab w hw, show b = 1 from congrArg Subtype.val e,
            hT'.map_one w (d.target_subset hw)])))
    show volume (T a '' (d.map '' d.targetSet F') ∩ _) = 0
    rw [image_image, show (fun w => T a (d.map w)) '' d.targetSet F' =
        d.map '' (T' b '' d.targetSet F') by
      rw [image_image]; exact image_congr fun w hw => (hab w (hX.subset hw)).symm,
      ← d.injOn_map.image_inter (hX.isHolomorphicAction.subset_image ⟨b, hb⟩ hX.subset) hX.subset]
    exact hnullimage (inter_subset_right.trans hX.subset) (hX.isWandering ⟨b, hb⟩ hb1)
  refine ⟨hW.isOpen, hFm, hsub, hW.differentiableOn, hW.mapsTo, hW.map_one, hW.map_mul, ?_,
    fun a b hab => hW.isHolomorphicAction.aedisjoint_image hsub hwander hab, hW.exists_finite⟩
  have hnull : volume (d.source \ d.map '' d.target ∪
      d.map '' (d.target \ ⋃ b : d.targetGroup, T' b '' d.targetSet F')) = 0 :=
    measure_union_null d.conull (hnullimage sdiff_subset (ae_le_set.1 hX.cover))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz hzW
  simp only [mem_union, not_or] at hz
  obtain ⟨w, hw, rfl⟩ : z ∈ d.map '' d.target := by_contra fun hn => hz.1 ⟨hzW, hn⟩
  obtain ⟨b, v, hv, rfl⟩ := mem_iUnion.1 (by_contra fun hn => hz.2 ⟨w, ⟨hw, hn⟩, rfl⟩ :
    w ∈ ⋃ b : d.targetGroup, T' b '' d.targetSet F')
  obtain ⟨a, ha, hab⟩ := d.equivariant b b.2
  exact mem_iUnion.2 ⟨⟨a, ha⟩, _, mem_image_of_mem _ hv, (hab v (hX.subset hv)).symm⟩

include hT hT' in
/-- **The mass of the form.** -/
theorem lintegral_pulled (hφ : ∀ a, ∀ z ∈ U, pullback (T a) φ z = φ z) :
    ∫⁻ z in d.targetSet F', ‖d.pulled φ z‖ₑ = ∫⁻ z in d.sourceSet F, ‖φ z‖ₑ := by
  have hX := d.isTiling_target hT'
  rw [← (d.isTiling_image hT hT').setLIntegral_eq (d.isTiling_source hT) (f := fun z => ‖φ z‖ₑ)
      (fun a z hz => by rw [← enorm_pullback, hφ a z (d.source_subset hz)]),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hX.measurableSet
      (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv d.map z)).restrictScalars ℝ)
      (fun z hz => ((d.differentiableOn_map.differentiableAt
        (d.isOpen_target.mem_nhds (hX.subset hz))).hasDerivAt.hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt) (d.injOn_map.mono hX.subset)]
  refine setLIntegral_congr_fun hX.measurableSet fun z hz => ?_
  rw [pulled, indicator_of_mem (hX.subset hz), enorm_pullback]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, abs_of_nonneg (normSq_nonneg _)]

variable (hφ : φ ∈ invariantDifferentials T U F) (hi : IntegrableOn φ (d.sourceSet F))

include hT hT' hφ hi in
/-- The form is integrable on the fundamental set of the target. -/
theorem integrableOn_pulled : IntegrableOn (d.pulled φ) (d.targetSet F') := by
  have hX := d.isTiling_target hT'
  refine ⟨((d.differentiableOn_pulled hφ.1).continuousOn.mono
    (hX.subset.trans d.target_subset)).aestronglyMeasurable hX.measurableSet, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, d.lintegral_pulled hT hT' hφ.2.2.1]
  exact hi.2

include hT hT' hφ hi in
/-- The data of the series. -/
theorem automorphicData : AutomorphicData T' U' d.targetGroup (fun t : d.targetReps => (t : G'))
    (d.targetSet F') (d.pulled φ) :=
  Skinning.automorphicData_indicator hT' d.isOpen_target d.target_subset d.mapsTo_target
    d.isComplement_target
    (fun _ hb _ hz => d.pullback_pulled hT'.isHolomorphicAction hT.isHolomorphicAction hφ.2.2.1
      hb hz)
    ((d.integrableOn_pulled hT hT' hφ hi).congr_fun
      (fun _ hz => indicator_of_mem hz.1 _) (d.isTiling_target hT').measurableSet)

include hT hT' hφ hi in
/-- **The series is an invariant differential.** -/
theorem series_mem : d.series φ ∈ invariantDifferentials T' U' F' := by
  have hd := d.automorphicData hT hT' hφ hi
  exact indicator_mem_invariantDifferentials hT'
    (hd.differentiableOn_theta_of_tiling hT' (d.differentiableOn_pulled hφ.1))
    (hd.integrableOn_theta hT'.measurableSet hT'.subset hT'.isWandering
      ((d.differentiableOn_pulled hφ.1).continuousOn.aestronglyMeasurable
        hT'.isOpen.measurableSet))
    fun g _ hz => hd.pullback_theta g hz

include hT hT' hφ hi in
/-- **Duality.**  An invariant coefficient pairs with the series as with the form. -/
theorem setIntegral_mul_series {M : ℝ} (hνm : AEStronglyMeasurable ν (volume.restrict U'))
    (hνb : ∀ᵐ z, z ∈ U' → ‖ν z‖ ≤ M)
    (hν : ∀ g, ∀ᵐ z, z ∈ U' → ν (T' g z) * conj (deriv (T' g) z) = ν z * deriv (T' g) z) :
    ∫ z in F', ν z * d.series φ z = ∫ z in d.targetSet F', ν z * d.pulled φ z := by
  have hd := d.automorphicData hT hT' hφ hi
  rw [setIntegral_congr_fun hT'.measurableSet fun z hz => by
      rw [series, indicator_of_mem (hT'.subset hz)],
    hd.setIntegral_mul_theta hT'.measurableSet hT'.subset hT'.isWandering
      ((d.differentiableOn_pulled hφ.1).continuousOn.aestronglyMeasurable
        hT'.isOpen.measurableSet) hνm hνb hν,
    setIntegral_congr_set (inter_iUnion_image_ae_eq hT' hd.subset)]

include hT hT' hφ hi in
/-- **The mass of the form**, as an integral. -/
theorem mass_pulled : mass (d.pulled φ) (d.targetSet F') = mass φ (d.sourceSet F) := by
  rw [mass, mass, integral_norm_eq_lintegral_enorm (d.integrableOn_pulled hT hT' hφ hi).1,
    integral_norm_eq_lintegral_enorm hi.1, d.lintegral_pulled hT hT' hφ.2.2.1]

omit [Countable G] in
include hT' in
/-- **Coefficients correspond.**  The pairing of a form with a coefficient on the target is the
pairing of the differential with the coefficient carried to the source. -/
theorem setIntegral_mul_pulled (hμ : ∀ᵐ w, w ∈ d.target →
      μ (d.map w) * conj (deriv d.map w) = ν w * deriv d.map w) :
    ∫ z in d.targetSet F', ν z * d.pulled φ z = ∫ z in d.map '' d.targetSet F', μ z * φ z := by
  have hX := d.isTiling_target hT'
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hX.measurableSet
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv d.map z)).restrictScalars ℝ)
    (fun z hz => ((d.differentiableOn_map.differentiableAt
      (d.isOpen_target.mem_nhds (hX.subset hz))).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt) (d.injOn_map.mono hX.subset)]
  refine setIntegral_congr_ae hX.measurableSet ?_
  filter_upwards [hμ] with z hz hzX
  rw [pulled, indicator_of_mem (hX.subset hzX), pullback]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, abs_of_nonneg (normSq_nonneg _)]
  rw [Complex.normSq_eq_conj_mul_self]
  linear_combination -(deriv d.map z * φ (d.map z)) * hz (hX.subset hzX)

end DiscTransfer

end Kleinian.Gluing
