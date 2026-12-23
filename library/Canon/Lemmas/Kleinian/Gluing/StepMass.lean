/-
The masses of differentials in the charts of the discs and their descent along one step of gluing.
-/
import Canon.Lemmas.Kleinian.Gluing.ChartMass
import Canon.Lemmas.Kleinian.Gluing.DiscSum
import Canon.Lemmas.Kleinian.PoincareSeries.Contraction

/-!
# The step of the gluing map on the masses of points

A differential on tiled domains gives a measure on the half-plane charts of their discs: on each
disc the density of its length, restricted to the tile.  A point of a disc one step up goes down
by the map of the disc and an element of the group to a point of a tile of some disc.  What a
series gives to a set of points downstairs is, up to the loss, at least what the forms give to the
points above it, because the translates of the set form an invariant part of the domain.

## Main definitions

* `Kleinian.Gluing.tileMass`: the measure of the points of the discs.
* `Kleinian.Gluing.Descends`, `Kleinian.Gluing.descendDisc`: the points below.

## Main results

* `Kleinian.Gluing.DiscTransfer.setLIntegral_carried_le`: one disc.
* `Kleinian.Gluing.IsPartition.ae_exists_mem_tile`: the tiles of the discs cover.
* `Kleinian.Gluing.tileMass_univ_ge`: the measures are at least the norms.
* `Kleinian.Gluing.tileMass_not_descends`: almost every point descends.
* `Kleinian.Gluing.tileMass_preimage_descendDisc_le`: the measures along one step.
-/

open MeasureTheory Set Filter Topology Function Complex
open Kleinian.PoincareSeries Kleinian.QuadraticDifferential
open scoped ENNReal UpperHalfPlane

noncomputable section

namespace Kleinian.Gluing

variable {G G' : Type*} [Group G] [Group G'] {T : G → ℂ → ℂ} {U F : Set ℂ}
  {T' : G' → ℂ → ℂ} {U' F' : Set ℂ}

omit [Group G] in
/-- An invariant differential is measurable. -/
theorem measurable_of_mem_invariantDifferentials (hU : IsOpen U) {φ : ℂ → ℂ}
    (hφ : φ ∈ invariantDifferentials T U F) : Measurable φ := by
  classical
  have h : U.piecewise φ (fun _ => 0) = φ := funext fun z => by
    by_cases hz : z ∈ U
    · simp [hz]
    · simp [hz, hφ.2.2.2 z hz]
  exact h ▸ hφ.1.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet

/-- The translates of a part have on a fundamental set at most the mass of the part, for an
invariant density. -/
theorem setLIntegral_translates_le [Countable G] (h : IsTiling T U F) {A : Set ℂ}
    (hA : MeasurableSet A) (hAU : A ⊆ U) {f : ℂ → ℝ≥0∞}
    (hf : ∀ a, ∀ z ∈ U, ENNReal.ofReal (normSq (deriv (T a) z)) * f (T a z) = f z) :
    ∫⁻ z in F ∩ ⋃ g, T g '' A, f z ≤ ∫⁻ z in A, f z := by
  have hT := h.isHolomorphicAction
  have hm : ∀ g, MeasurableSet (A ∩ T g '' F) := fun g =>
    hA.inter (h.measurableSet_image g h.measurableSet h.subset)
  have hsub : F ∩ ⋃ g, T g '' A ⊆ ⋃ g : G, T g '' (A ∩ T g⁻¹ '' F) := by
    rintro z ⟨hzF, hz⟩
    obtain ⟨g, a, ha, rfl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨g, a, ⟨ha, T g a, hzF, hT.inv_apply_apply g (hAU ha)⟩, rfl⟩
  calc ∫⁻ z in F ∩ ⋃ g, T g '' A, f z
      ≤ ∑' g : G, ∫⁻ z in T g '' (A ∩ T g⁻¹ '' F), f z :=
        (lintegral_mono_set hsub).trans (lintegral_iUnion_le _ _)
    _ = ∑' g : G, ∫⁻ z in A ∩ T g '' F, f z := by
        rw [← (Equiv.inv G).tsum_eq fun g => ∫⁻ z in A ∩ T g '' F, f z]
        refine tsum_congr fun g => ?_
        rw [hT.setLIntegral_image g (hm g⁻¹) (inter_subset_left.trans hAU)]
        exact setLIntegral_congr_fun (hm g⁻¹) fun z hz => hf g z (hAU hz.1)
    _ = ∫⁻ z in ⋃ g, A ∩ T g '' F, f z :=
        (lintegral_iUnion₀ (fun g => (hm g).nullMeasurableSet)
          (fun g g' hne => (h.aedisjoint hne).mono inter_subset_right inter_subset_right) f).symm
    _ ≤ ∫⁻ z in A, f z := lintegral_mono_set (iUnion_subset fun g => inter_subset_left)

namespace DiscTransfer

variable (d : DiscTransfer T U T' U') {φ : ℂ → ℂ}

/-- The series of the lengths of the terms of the series. -/
def seriesEnorm (φ : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∑' t : d.targetReps, ‖pullback (T' t) (d.pulled φ) z‖ₑ

/-- The length of the series is at most the series of the lengths. -/
theorem enorm_series_le (φ : ℂ → ℂ) (z : ℂ) : ‖d.series φ z‖ₑ ≤ d.seriesEnorm φ z := by
  by_cases hz : z ∈ U'
  · rw [series, indicator_of_mem hz, cosetTheta]
    exact enorm_tsum_le_tsum_enorm
  · simp [series, indicator_of_notMem hz]

variable [Countable G] [Countable G'] (hT : IsTiling T U F) (hT' : IsTiling T' U' F')

omit [Countable G] [Countable G'] in
include hT' in
/-- The lengths of the terms are measurable on the fundamental set. -/
theorem aemeasurable_term (hφ : DifferentiableOn ℂ φ U) (t : G') :
    AEMeasurable (fun z => ‖pullback (T' t) (d.pulled φ) z‖ₑ) (volume.restrict F') := by
  have h1 : ContinuousOn (pullback (T' t) (d.pulled φ)) U' :=
    (((d.differentiableOn_pulled hφ).comp (hT'.differentiableOn t) (hT'.mapsTo t)).continuousOn).mul
      (((hT'.differentiableOn t).deriv hT'.isOpen).continuousOn.pow 2)
  exact ((h1.mono hT'.subset).aestronglyMeasurable hT'.measurableSet).enorm

omit [Countable G] in
include hT' in
/-- The series of the lengths is measurable on the fundamental set. -/
theorem aemeasurable_seriesEnorm (hφ : DifferentiableOn ℂ φ U) :
    AEMeasurable (d.seriesEnorm φ) (volume.restrict F') :=
  AEMeasurable.tsum fun t : d.targetReps => d.aemeasurable_term hT' hφ t

variable (hφ : φ ∈ invariantDifferentials T U F) (hi : IntegrableOn φ (d.sourceSet F))

include hT hT' hφ hi in
/-- The series of the lengths has at most the mass of the differential on the source. -/
theorem lintegral_seriesEnorm_le :
    ∫⁻ z in F', d.seriesEnorm φ z ≤ ∫⁻ z in d.sourceSet F, ‖φ z‖ₑ := by
  have hd := d.automorphicData hT hT' hφ hi
  rw [show d.seriesEnorm φ = fun z => ∑' t : d.targetReps, ‖pullback (T' t) (d.pulled φ) z‖ₑ from
    rfl, lintegral_tsum fun t : d.targetReps => d.aemeasurable_term hT' hφ.1 t,
    hd.tsum_lintegral_term hT'.measurableSet hT'.subset hT'.isWandering]
  exact (lintegral_mono_set inter_subset_left).trans_eq (d.lintegral_pulled hT hT' hφ.2.2.1)

include hT hT' hφ in
/-- **One disc.**  The differential has on the image of an invariant part of the target at most
the series of the lengths on that part. -/
theorem setLIntegral_carried_le {B : Set ℂ} (hB : MeasurableSet B)
    (hBinv : ∀ b, MapsTo (T' b) B B) :
    ∫⁻ z in d.sourceSet F ∩ d.map '' (d.target ∩ B), ‖φ z‖ₑ ≤
      ∫⁻ z in F' ∩ B, d.seriesEnorm φ z := by
  have hX := d.isTiling_target hT'
  have hW := d.isTiling_source hT
  have hS : MeasurableSet (d.map '' (d.target ∩ B)) :=
    (d.isOpen_target.measurableSet.inter hB).image_of_continuousOn_injOn
      (d.differentiableOn_map.continuousOn.mono inter_subset_left)
      (d.injOn_map.mono inter_subset_left)
  -- the image is invariant under the stabiliser of the source
  have hSinv : ∀ a ∈ d.sourceGroup, MapsTo (T a) (d.map '' (d.target ∩ B))
      (d.map '' (d.target ∩ B)) := by
    rintro a ha _ ⟨w, ⟨hw, hwB⟩, rfl⟩
    obtain ⟨b, hb, hab⟩ := d.surjective a ha
    exact ⟨T' b w, ⟨d.mapsTo_target b hb hw, hBinv b hwB⟩, hab w hw⟩
  have hf : ∀ (a : d.sourceGroup), ∀ z ∈ d.source,
      ENNReal.ofReal (normSq (deriv (T a) z)) *
        (d.map '' (d.target ∩ B)).indicator (‖φ ·‖ₑ) (T a z) =
      (d.map '' (d.target ∩ B)).indicator (‖φ ·‖ₑ) z := fun a z hz => by
    by_cases hzS : z ∈ d.map '' (d.target ∩ B)
    · rw [indicator_of_mem hzS, indicator_of_mem (hSinv a a.2 hzS), ← enorm_pullback,
        hφ.2.2.1 a z (d.source_subset hz)]
    · rw [indicator_of_notMem hzS, indicator_of_notMem, mul_zero]
      intro h
      apply hzS
      have := hSinv _ (inv_mem a.2) h
      rwa [hT.isHolomorphicAction.inv_apply_apply _ (d.source_subset hz)] at this
  have key := (d.isTiling_image hT hT').setLIntegral_eq hW hf
  rw [setLIntegral_indicator hS, setLIntegral_indicator hS, inter_comm (d.map '' (d.target ∩ B))
    (d.sourceSet F), ← d.injOn_map.image_inter inter_subset_left hX.subset] at key
  rw [← key, show d.target ∩ B ∩ d.targetSet F' = d.targetSet F' ∩ B by
    rw [inter_comm, ← inter_assoc, inter_eq_left.2 hX.subset],
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hX.measurableSet.inter hB)
      (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv d.map z)).restrictScalars ℝ)
      (fun z hz => ((d.differentiableOn_map.differentiableAt
        (d.isOpen_target.mem_nhds (hX.subset hz.1))).hasDerivAt.hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt) (d.injOn_map.mono (inter_subset_left.trans hX.subset))]
  calc _ = ∫⁻ z in d.targetSet F' ∩ B, ‖d.pulled φ z‖ₑ := by
        refine setLIntegral_congr_fun (hX.measurableSet.inter hB) fun z hz => ?_
        rw [pulled, indicator_of_mem (hX.subset hz.1), enorm_pullback]
        simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
          Algebra.norm_complex_apply, abs_of_nonneg (normSq_nonneg _)]
    _ ≤ ∑' t : d.targetReps, ∫⁻ z in T' t '' (F' ∩ B), ‖d.pulled φ z‖ₑ := by
        refine (lintegral_mono_set ?_).trans (lintegral_iUnion_le _ _)
        rintro z ⟨⟨-, hz⟩, hzB⟩
        obtain ⟨t, ht, w, hw, rfl⟩ := mem_iUnion₂.1 hz
        refine mem_iUnion.2 ⟨⟨t, ht⟩, w, ⟨hw, ?_⟩, rfl⟩
        have := hBinv t⁻¹ hzB
        rwa [hT'.isHolomorphicAction.inv_apply_apply t (hT'.subset hw)] at this
    _ = ∑' t : d.targetReps, ∫⁻ z in F' ∩ B, ‖pullback (T' t) (d.pulled φ) z‖ₑ := by
        refine tsum_congr fun t => ?_
        rw [hT'.isHolomorphicAction.setLIntegral_image t (hT'.measurableSet.inter hB)
          (inter_subset_left.trans hT'.subset)]
        exact lintegral_congr fun z => (enorm_pullback _ _ z).symm
    _ = ∫⁻ z in F' ∩ B, d.seriesEnorm φ z :=
        (lintegral_tsum fun t : d.targetReps => (d.aemeasurable_term hT' hφ.1 t).mono_set
          inter_subset_left).symm

end DiscTransfer

/-- The tiles of the parts of a partition have translates that cover the domain. -/
theorem IsPartition.ae_exists_mem_tile [Countable G] {ι : Type*} {W : ι → Set ℂ}
    {K : ι → Subgroup G} {R : ι → Set G} (hP : IsPartition T U W K R) (h : IsTiling T U F) :
    ∀ᵐ z, z ∈ U → ∃ k g, T g z ∈ W k ∩ ⋃ t ∈ R k, T t '' F := by
  filter_upwards [hP.cover, h.cover] with z hz hzF hzU
  obtain ⟨k, a, w, hw, rfl⟩ := hz hzU
  obtain ⟨b, f, hf, hfe⟩ := mem_iUnion.1 (hzF hzU)
  obtain ⟨⟨⟨c, hc⟩, r, hr⟩, hcr⟩ := (hP.isComplement k).2 (a⁻¹ * b)
  have hwU := hP.subset k hw
  -- `a⁻¹ * b = c * r`, so `w` and `T r f` differ by an element of the stabiliser
  have hwe : w = T c (T r f) := by
    rw [← h.map_mul _ _ f (h.subset hf), show c * r = a⁻¹ * b from hcr,
      h.map_mul _ _ f (h.subset hf), hfe, h.isHolomorphicAction.inv_apply_apply a hwU]
  refine ⟨k, c⁻¹ * a⁻¹, ?_⟩
  rw [h.map_mul _ _ _ (h.mapsTo a hwU), h.isHolomorphicAction.inv_apply_apply a hwU]
  refine ⟨hP.mapsTo k _ (inv_mem hc) hw, mem_iUnion₂.2 ⟨r, hr, f, hf, ?_⟩⟩
  rw [hwe, h.isHolomorphicAction.inv_apply_apply c (h.mapsTo r (h.subset hf))]

section Points

variable {J : Type*} [MeasurableSpace J]

/-- **The measure of the points**: on each disc the length of the differential, read in the chart
of the disc, on the tile. -/
def tileMass (h : J → ℂ → ℂ) (D : J → Set ℂ) (φ : J → ℂ → ℂ) : Measure (J × ℍ) :=
  Measure.sum fun k => (((volume : Measure ℍ).withDensity (chartDensity (h k) (‖φ k ·‖ₑ))).restrict
    ((fun τ : ℍ => h k τ) ⁻¹' D k)).map (Prod.mk k)

variable [Countable J] [MeasurableSingletonClass J] {h : J → ℂ → ℂ} {D : J → Set ℂ}
  {φ : J → ℂ → ℂ} (hh : ∀ k, DifferentiableOn ℂ (h k) {z : ℂ | 0 < z.im})
  (hinj : ∀ k, InjOn (h k) {z : ℂ | 0 < z.im}) (hD : ∀ k, MeasurableSet (D k))
  (hφ : ∀ k, Measurable (φ k))

include hh hinj hD hφ

omit [Countable J] [MeasurableSingletonClass J] in
/-- The mass of a measurable set of points. -/
theorem tileMass_apply {A : Set (J × ℍ)} (hA : MeasurableSet A) :
    tileMass h D φ A = ∑' k, ∫⁻ z in D k ∩ (fun τ : ℍ => h k τ) '' (Prod.mk k ⁻¹' A), ‖φ k z‖ₑ := by
  rw [tileMass, Measure.sum_apply _ hA]
  refine tsum_congr fun k => ?_
  have hS : MeasurableSet (Prod.mk k ⁻¹' A) := measurable_prodMk_left hA
  have hP : MeasurableSet ((fun τ : ℍ => h k τ) ⁻¹' D k) :=
    (continuous_chart (hh k)).measurable (hD k)
  rw [Measure.map_apply measurable_prodMk_left hA, Measure.restrict_apply hS,
    withDensity_apply _ (hS.inter hP),
    setLIntegral_chartDensity (hh k) (hinj k) (hφ k).enorm (hS.inter hP), image_inter_preimage,
    inter_comm]

/-- A bound on the mass of a set of points. -/
theorem tileMass_le_of_forall {A : Set (J × ℍ)} {S : J → Set ℂ} (hS : ∀ k, MeasurableSet (S k))
    (hAS : ∀ k (τ : ℍ), (k, τ) ∈ A → h k τ ∈ D k → h k τ ∈ S k) :
    tileMass h D φ A ≤ ∑' k, ∫⁻ z in D k ∩ S k, ‖φ k z‖ₑ := by
  set A' : Set (J × ℍ) := ⋃ k, {k} ×ˢ ((fun τ : ℍ => h k τ) ⁻¹' ((D k)ᶜ ∪ S k))
  have hA' : MeasurableSet A' := MeasurableSet.iUnion fun k =>
    (measurableSet_singleton k).prod
      ((continuous_chart (hh k)).measurable ((hD k).compl.union (hS k)))
  refine (measure_mono (show A ⊆ A' from fun ⟨k, τ⟩ hq =>
    mem_iUnion.2 ⟨k, rfl, imp_iff_not_or.1 (hAS k τ hq)⟩)).trans ?_
  rw [tileMass_apply hh hinj hD hφ hA']
  refine ENNReal.tsum_le_tsum fun k => lintegral_mono_set ?_
  rintro z ⟨hzD, τ, hτ, rfl⟩
  obtain ⟨k', hk, hτ'⟩ := mem_iUnion.1 hτ
  obtain rfl : k = k' := hk
  exact ⟨hzD, hτ'.resolve_left (not_not.2 hzD)⟩

end Points

section Step

variable {I J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
  {G : I → Type*} [∀ i, Group (G i)] [∀ i, Countable (G i)] {T : ∀ i, G i → ℂ → ℂ}
  {U F : I → Set ℂ} {pc : J → I} {h : J → ℂ → ℂ} {D : J → Set ℂ}

omit [MeasurableSingletonClass J] in
/-- **The measures are at least the norms.**  If the translates of the tiles of the discs cover
the domains, the masses of a differential sum to at most the measure of all points. -/
theorem tileMass_univ_ge [Fintype I] [Countable J] (hT : ∀ i, IsTiling (T i) (U i) (F i))
    (hh : ∀ k, DifferentiableOn ℂ (h k) {z : ℂ | 0 < z.im})
    (hinj : ∀ k, InjOn (h k) {z : ℂ | 0 < z.im}) (hDm : ∀ k, MeasurableSet (D k))
    (hDU : ∀ k, D k ⊆ U (pc k)) (hDh : ∀ k, D k ⊆ range fun τ : ℍ => h k τ)
    (hcover : ∀ i, ∀ᵐ z, z ∈ U i → ∃ k, pc k = i ∧ ∃ g, T i g z ∈ D k) {φ : I → ℂ → ℂ}
    (hφ : ∀ i, φ i ∈ invariantDifferentials (T i) (U i) (F i)) :
    ENNReal.ofReal (∑ i, mass (φ i) (F i)) ≤ tileMass h D (fun k => φ (pc k)) univ := by
  classical
  rw [tileMass_apply hh hinj hDm
    (fun k => measurable_of_mem_invariantDifferentials (hT _).isOpen (hφ (pc k))) MeasurableSet.univ,
    ENNReal.ofReal_sum_of_nonneg fun i _ => mass_nonneg _ _]
  simp only [preimage_univ, image_univ, inter_eq_left.2 (hDh _)]
  calc ∑ i, ENNReal.ofReal (mass (φ i) (F i))
      ≤ ∑ i, ∑' k, if pc k = i then ∫⁻ z in D k, ‖φ (pc k) z‖ₑ else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mass, ofReal_integral_norm_eq_lintegral_enorm (hφ i).2.1]
        calc ∫⁻ z in F i, ‖φ i z‖ₑ
            ≤ ∫⁻ z in ⋃ k, ⋃ (_ : pc k = i), F i ∩ ⋃ g, T i g '' D k, ‖φ i z‖ₑ := by
              refine lintegral_mono_set' ?_
              filter_upwards [hcover i] with z hz hzF
              obtain ⟨k, hk, g, hg⟩ := hz ((hT i).subset hzF)
              exact mem_iUnion₂.2 ⟨k, hk, hzF, mem_iUnion.2 ⟨g⁻¹, _, hg,
                (hT i).isHolomorphicAction.inv_apply_apply g ((hT i).subset hzF)⟩⟩
          _ ≤ ∑' k, ∫⁻ z in ⋃ (_ : pc k = i), F i ∩ ⋃ g, T i g '' D k, ‖φ i z‖ₑ :=
              lintegral_iUnion_le _ _
          _ ≤ _ := ENNReal.tsum_le_tsum fun k => by
              by_cases hk : pc k = i
              · subst hk
                simp only [iUnion_true, if_true]
                exact setLIntegral_translates_le (hT _) (hDm k) (hDU k) fun a z hz => by
                  rw [← enorm_pullback, (hφ (pc k)).2.2.1 a z hz]
              · simp [hk]
    _ = ∑' k, ∫⁻ z in D k, ‖φ (pc k) z‖ₑ := by
        rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
        exact tsum_congr fun k => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

variable {G' : I → Type*} [∀ i, Group (G' i)] {T' : ∀ i, G' i → ℂ → ℂ}
  {U' F' : I → Set ℂ} {h' : J → ℂ → ℂ} {τ : J → J}
  (d : ∀ j, DiscTransfer (T' (pc j)) (U' (pc j)) (T (pc (τ j))) (U (pc (τ j))))

/-- `q'` is below `q`: a point of the target over `q` has a translate at the point `q'` of a
tile. -/
def Descends (h' h : J → ℂ → ℂ) (D : J → Set ℂ) (q q' : J × ℍ) : Prop :=
  pc q'.1 = pc (τ q.1) ∧ ∃ g : G (pc (τ q.1)), ∃ u ∈ (d q.1).target,
    (d q.1).map u = h' q.1 q.2 ∧ T (pc (τ q.1)) g u = h q'.1 q'.2 ∧ h q'.1 q'.2 ∈ D q'.1

open Classical in
/-- A point below `q`; `q` itself if there is none. -/
def descendDisc (h' h : J → ℂ → ℂ) (D : J → Set ℂ) (q : J × ℍ) : J × ℍ :=
  if hq : ∃ q', Descends d h' h D q q' then hq.choose else q

omit [MeasurableSpace J] [MeasurableSingletonClass J] [∀ i, Countable (G i)] in
/-- The chosen point is below, if one is. -/
theorem descends_descendDisc {q : J × ℍ} (hq : ∃ q', Descends d h' h D q q') :
    Descends d h' h D q (descendDisc d h' h D q) := by
  rw [descendDisc, dif_pos hq]
  exact hq.choose_spec

variable [∀ i, Countable (G' i)] (hT : ∀ i, IsTiling (T i) (U i) (F i))
  (hT' : ∀ i, IsTiling (T' i) (U' i) (F' i))
  (hh : ∀ k, DifferentiableOn ℂ (h k) {z : ℂ | 0 < z.im})
  (hinj : ∀ k, InjOn (h k) {z : ℂ | 0 < z.im}) (hDm : ∀ k, MeasurableSet (D k))
  (hDU : ∀ k, D k ⊆ U (pc k)) (hDh : ∀ k, D k ⊆ range fun τ : ℍ => h k τ)
  (hcover : ∀ i, ∀ᵐ z, z ∈ U i → ∃ k, pc k = i ∧ ∃ g, T i g z ∈ D k)
  (hh' : ∀ k, DifferentiableOn ℂ (h' k) {z : ℂ | 0 < z.im})
  (hinj' : ∀ k, InjOn (h' k) {z : ℂ | 0 < z.im}) {ψ : I → ℂ → ℂ}
  (hψ : ∀ i, ψ i ∈ invariantDifferentials (T' i) (U' i) (F' i))

omit [∀ i, Countable (G i)] in
include hT' hh' hinj' hψ hDh hcover in
/-- **Almost every point descends.** -/
theorem tileMass_not_descends [Countable J] :
    tileMass h' (fun j => (d j).sourceSet (F' (pc j))) (fun j => ψ (pc j))
      {q | ¬ Descends d h' h D q (descendDisc d h' h D q)} = 0 := by
  choose N hsub hNm hN using fun i => exists_measurable_superset_of_null (ae_iff.1 (hcover i))
  set good : J → Set ℂ := fun j => (d j).map '' ((d j).target \ N (pc (τ j)))
  have hgood : ∀ j, MeasurableSet (good j) := fun j =>
    (MeasurableSet.diff (d j).isOpen_target.measurableSet (hNm _)).image_of_continuousOn_injOn
      ((d j).differentiableOn_map.continuousOn.mono sdiff_subset) ((d j).injOn_map.mono sdiff_subset)
  refine le_antisymm ((tileMass_le_of_forall hh' hinj'
    (fun j => ((d j).isTiling_source (hT' _)).measurableSet)
    (fun j => measurable_of_mem_invariantDifferentials (hT' _).isOpen (hψ (pc j)))
    (S := fun j => (d j).source \ good j) (fun j => MeasurableSet.diff (d j).isOpen_source.measurableSet (hgood j))
    fun j σ hq hσD => ⟨hσD.1, ?_⟩).trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun j => ?_))) zero_le
  · rintro ⟨u, ⟨hu, huN⟩, hue⟩
    refine hq (descends_descendDisc d ?_)
    obtain ⟨k, hk, g, hg⟩ := by_contra (fun hn => huN (hsub _ hn) :
      ¬(u ∈ U (pc (τ j)) → ∃ k, pc k = pc (τ j) ∧ ∃ g, T (pc (τ j)) g u ∈ D k) → False)
        ((d j).target_subset hu)
    obtain ⟨σ', hσ'⟩ := hDh k hg
    exact ⟨(k, σ'), hk, g, u, hu, hue, hσ'.symm, by simpa [hσ'] using hg⟩
  · refine setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right ?_)
    refine measure_mono_null (t := ((d j).source \ (d j).map '' (d j).target) ∪
      (d j).map '' ((d j).target ∩ N (pc (τ j)))) (fun z hz => ?_) (measure_union_null (d j).conull
        (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
          (((d j).differentiableOn_map.restrictScalars ℝ).mono inter_subset_left)
          (measure_mono_null inter_subset_right (hN _))))
    by_cases hzm : z ∈ (d j).map '' (d j).target
    · obtain ⟨u, hu, rfl⟩ := hzm
      exact Or.inr ⟨u, ⟨hu, by_contra fun hn => hz.2 ⟨u, ⟨hu, hn⟩, rfl⟩⟩, rfl⟩
    · exact Or.inl ⟨hz.1, hzm⟩

variable [Fintype I] [Fintype J] [DecidableEq I]
  (hi : ∀ j, IntegrableOn (ψ (pc j)) ((d j).sourceSet (F' (pc j))))

include hT hT' hh hinj hDm hDU hDh hcover hh' hinj' hψ hi in
/-- **The measures along one step.**  The points above a set have at most the measure of the set
for the series and the loss. -/
theorem tileMass_preimage_descendDisc_le (A : Set (J × ℍ)) :
    tileMass h' (fun j => (d j).sourceSet (F' (pc j))) (fun j => ψ (pc j))
        (descendDisc d h' h D ⁻¹' A) ≤
      tileMass h D (fun k => ∑ j with pc (τ j) = pc k, (d j).series (ψ (pc j))) A +
        ENNReal.ofReal (∑ j, mass (ψ (pc j)) ((d j).sourceSet (F' (pc j))) -
          ∑ i, mass (∑ j with pc (τ j) = i, (d j).series (ψ (pc j))) (F i)) := by
  set θ : I → ℂ → ℂ := fun i => ∑ j with pc (τ j) = i, (d j).series (ψ (pc j)) with hθdef
  set S : I → ℂ → ℝ≥0∞ := fun i z => ∑ j with pc (τ j) = i, (d j).seriesEnorm (ψ (pc j)) z
  have hθ : ∀ i, θ i ∈ invariantDifferentials (T i) (U i) (F i) := fun i => by
    refine Submodule.sum_mem _ fun j hj => ?_
    obtain rfl := (Finset.mem_filter.1 hj).2
    exact (d j).series_mem (hT' _) (hT _) (hψ _) (hi j)
  have hθm : ∀ i, Measurable (θ i) := fun i =>
    measurable_of_mem_invariantDifferentials (hT i).isOpen (hθ i)
  set A' := toMeasurable (tileMass h D fun k => θ (pc k)) A
  have hA' : MeasurableSet A' := measurableSet_toMeasurable _ _
  -- the translates of the set are an invariant part of each domain
  set P : J → Set ℂ := fun k => D k ∩ (fun τ : ℍ => h k τ) '' (Prod.mk k ⁻¹' A')
  have hPm : ∀ k, MeasurableSet (P k) := fun k => (hDm k).inter
    ((measurable_prodMk_left hA').image_of_continuousOn_injOn
      (continuous_chart (hh k)).continuousOn
      fun a _ b _ e => UpperHalfPlane.ext (hinj k a.im_pos b.im_pos e))
  set B : I → Set ℂ := fun i => ⋃ k, ⋃ (_ : pc k = i), ⋃ g, T i g '' P k
  have hPU : ∀ k, P k ⊆ U (pc k) := fun k => inter_subset_left.trans (hDU k)
  have hBm : ∀ i, MeasurableSet (B i) := fun i => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun hk => MeasurableSet.iUnion fun g =>
      (hT i).measurableSet_image g (hPm k) (hk ▸ hPU k)
  have hBinv : ∀ i b, MapsTo (T i b) (B i) (B i) := fun i b z hz => by
    obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨g, w, hw, rfl⟩ := mem_iUnion.1 hz
    subst hk
    exact mem_iUnion₂.2 ⟨k, rfl, mem_iUnion.2 ⟨b * g, w, hw, (hT _).map_mul b g w (hPU k hw)⟩⟩
  set C : J → Set ℂ := fun j => (d j).map '' ((d j).target ∩ B (pc (τ j)))
  have hCm : ∀ j, MeasurableSet (C j) := fun j =>
    ((d j).isOpen_target.measurableSet.inter (hBm _)).image_of_continuousOn_injOn
      ((d j).differentiableOn_map.continuousOn.mono inter_subset_left)
      ((d j).injOn_map.mono inter_subset_left)
  -- above the set, and in an invariant part
  have hup : tileMass h' (fun j => (d j).sourceSet (F' (pc j))) (fun j => ψ (pc j))
      (descendDisc d h' h D ⁻¹' A) ≤ ∑ i, ∫⁻ z in F i ∩ B i, S i z := by
    refine (measure_mono (t := {q | ¬ Descends d h' h D q (descendDisc d h' h D q)} ∪
      {q | Descends d h' h D q (descendDisc d h' h D q) ∧ descendDisc d h' h D q ∈ A'})
      fun q hq => (em _).symm.imp id fun hd => ⟨hd, subset_toMeasurable _ _ hq⟩).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [tileMass_not_descends d hT' hDh hcover hh' hinj' hψ, zero_add]
    refine (tileMass_le_of_forall hh' hinj' (fun j => ((d j).isTiling_source (hT' _)).measurableSet)
      (fun j => measurable_of_mem_invariantDifferentials (hT' _).isOpen (hψ (pc j)))
      (S := C) hCm fun j σ hq _ => ?_).trans ?_
    · obtain ⟨⟨hk, g, u, hu, hue, hgu, hD⟩, hA⟩ := hq
      refine ⟨u, ⟨hu, mem_iUnion₂.2 ⟨_, hk, mem_iUnion.2 ⟨g⁻¹, T _ g u, ?_,
        (hT _).isHolomorphicAction.inv_apply_apply g ((d j).target_subset hu)⟩⟩⟩, hue⟩
      rw [hgu]
      exact ⟨hD, _, hA, rfl⟩
    rw [tsum_fintype, ← Finset.sum_fiberwise Finset.univ fun j => pc (τ j)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_finsetSum' _ fun j hj => ?_]
    · refine Finset.sum_le_sum fun j hj => ?_
      obtain rfl := (Finset.mem_filter.1 hj).2
      exact (d j).setLIntegral_carried_le (hT' _) (hT _) (hψ _) (hBm _) (hBinv _)
    · obtain rfl := (Finset.mem_filter.1 hj).2
      exact ((d j).aemeasurable_seriesEnorm (hT _) (hψ _).1).mono_set inter_subset_left
  -- the translates have at most the measure of the set
  have hdown : ∑ i, ∫⁻ z in F i ∩ B i, ‖θ i z‖ₑ ≤ tileMass h D (fun k => θ (pc k)) A := by
    rw [← measure_toMeasurable A, tileMass_apply hh hinj hDm (fun k => hθm _) hA', tsum_fintype,
      ← Finset.sum_fiberwise Finset.univ pc]
    refine Finset.sum_le_sum fun i _ => ?_
    refine ((lintegral_mono_set ?_).trans (lintegral_iUnion_le
      (fun k : {k // k ∈ Finset.univ.filter fun k => pc k = i} => F i ∩ ⋃ g, T i g '' P k) _)).trans
      ?_
    · rintro z ⟨hzF, hz⟩
      obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion.2 ⟨⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩, hzF, hz⟩
    · rw [tsum_fintype, Finset.univ_eq_attach, ← Finset.sum_attach (Finset.univ.filter _)]
      refine Finset.sum_le_sum fun k _ => ?_
      obtain ⟨k, hk⟩ := k
      obtain rfl := (Finset.mem_filter.1 hk).2
      exact setLIntegral_translates_le (hT _) (hPm k) (hPU k) fun a z hz => by
        rw [← enorm_pullback, (hθ (pc k)).2.2.1 a z hz]
  -- the excess over the series is at most the loss
  have hexcess : ∀ i, (∫⁻ z in F i ∩ B i, S i z) + ∫⁻ z in F i, ‖θ i z‖ₑ ≤
      (∫⁻ z in F i ∩ B i, ‖θ i z‖ₑ) + ∫⁻ z in F i, S i z := fun i => by
    have hle : ∀ z, ‖θ i z‖ₑ ≤ S i z := fun z => by
      simp only [θ, S, Finset.sum_apply]
      exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (d j).enorm_series_le _ z)
    rw [← lintegral_inter_add_sdiff (‖θ i ·‖ₑ) (F i) (hBm i),
      ← lintegral_inter_add_sdiff (S i) (F i) (hBm i), add_left_comm]
    exact add_le_add le_rfl (add_le_add le_rfl (lintegral_mono hle))
  have htotal : ∑ i, ∫⁻ z in F i, S i z ≤
      ENNReal.ofReal (∑ j, mass (ψ (pc j)) ((d j).sourceSet (F' (pc j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mass_nonneg _ _,
      ← Finset.sum_fiberwise Finset.univ fun j => pc (τ j)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_finsetSum' _ fun j hj => ?_]
    · refine Finset.sum_le_sum fun j hj => ?_
      obtain rfl := (Finset.mem_filter.1 hj).2
      rw [mass, ofReal_integral_norm_eq_lintegral_enorm (hi j)]
      exact (d j).lintegral_seriesEnorm_le (hT' _) (hT _) (hψ _) (hi j)
    · obtain rfl := (Finset.mem_filter.1 hj).2
      exact (d j).aemeasurable_seriesEnorm (hT _) (hψ _).1
  refine hup.trans ?_
  have hM : ∑ i, ∫⁻ z in F i, ‖θ i z‖ₑ = ENNReal.ofReal (∑ i, mass (θ i) (F i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mass_nonneg _ _]
    exact Finset.sum_congr rfl fun i _ =>
      (ofReal_integral_norm_eq_lintegral_enorm (hθ i).2.1).symm
  have key := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hexcess i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hM] at key
  replace key := key.trans (add_le_add hdown htotal)
  rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun i _ => mass_nonneg _ _)]
  refine le_trans ?_ (add_tsub_le_assoc)
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top key

end Step

end Kleinian.Gluing
