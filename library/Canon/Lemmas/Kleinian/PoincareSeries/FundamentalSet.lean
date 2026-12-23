/-
Sets with disjoint translates and integrals of invariant densities over cosets.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.Contraction

/-!
# Unfolding invariant densities

A countable group `G` acts on an open set of the plane by holomorphic injections.  A density is
invariant under a subgroup `H` when each of its elements carries it to itself with the Jacobian
`|T'|²`, as `|φ|` for an automorphic `φ` of weight four does.  Its integral over a fundamental
set of `H` is the sum, over the cosets of `H`, of its integrals over the translates of a
fundamental set of `G`.

## Main results

* `Kleinian.PoincareSeries.IsHolomorphicAction`: the actions.
* `Kleinian.PoincareSeries.IsHolomorphicAction.tsum_lintegral_translate`: unfolding of
  non-negative densities.
* `Kleinian.PoincareSeries.IsHolomorphicAction.hasSum_integral_translate`: unfolding of
  integrable densities.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

noncomputable section

namespace Kleinian.PoincareSeries

variable {G : Type*} [Group G]

/-- The group acts on the open set `Ω` by holomorphic injections. -/
structure IsHolomorphicAction (T : G → ℂ → ℂ) (Ω : Set ℂ) : Prop where
  isOpen : IsOpen Ω
  isAutomorphy : ∀ g, IsAutomorphy Ω (T g)
  map_one : ∀ z ∈ Ω, T 1 z = z
  map_mul : ∀ g h, ∀ z ∈ Ω, T (g * h) z = T g (T h z)

/-- The translates of `F` by a group are disjoint up to null sets. -/
def IsWandering (T : G → ℂ → ℂ) (F : Set ℂ) : Prop :=
  ∀ g ≠ 1, volume (T g '' F ∩ F) = 0

namespace IsHolomorphicAction

variable {T : G → ℂ → ℂ} {Ω : Set ℂ} (hT : IsHolomorphicAction T Ω)
include hT

theorem apply_inv_apply (g : G) {z : ℂ} (hz : z ∈ Ω) : T g (T g⁻¹ z) = z := by
  rw [← hT.map_mul g g⁻¹ z hz, mul_inv_cancel, hT.map_one z hz]

theorem inv_apply_apply (g : G) {z : ℂ} (hz : z ∈ Ω) : T g⁻¹ (T g z) = z := by
  simpa using hT.apply_inv_apply g⁻¹ hz

theorem mapsTo (g : G) : MapsTo (T g) Ω Ω :=
  (hT.isAutomorphy g).mapsTo

theorem differentiableAt (g : G) {z : ℂ} (hz : z ∈ Ω) : DifferentiableAt ℂ (T g) z :=
  (hT.isAutomorphy g).differentiableOn.differentiableAt (hT.isOpen.mem_nhds hz)

/-- The chain rule for the derivatives of the action. -/
theorem deriv_mul (g h : G) {z : ℂ} (hz : z ∈ Ω) :
    deriv (T (g * h)) z = deriv (T g) (T h z) * deriv (T h) z := by
  have he : T (g * h) =ᶠ[𝓝 z] T g ∘ T h :=
    eventually_of_mem (hT.isOpen.mem_nhds hz) (hT.map_mul g h)
  rw [he.deriv_eq, deriv_comp z (hT.differentiableAt g (hT.mapsTo h hz))
    (hT.differentiableAt h hz)]

theorem deriv_one {z : ℂ} (hz : z ∈ Ω) : deriv (T 1) z = 1 := by
  have he : T 1 =ᶠ[𝓝 z] id := eventually_of_mem (hT.isOpen.mem_nhds hz) hT.map_one
  rw [he.deriv_eq, deriv_id]

theorem deriv_ne_zero (g : G) {z : ℂ} (hz : z ∈ Ω) : deriv (T g) z ≠ 0 := fun h => by
  simpa [hT.deriv_one hz, h] using hT.deriv_mul g⁻¹ g hz

theorem subset_image (g : G) {S : Set ℂ} (hS : S ⊆ Ω) : T g '' S ⊆ Ω :=
  (image_mono hS).trans (hT.mapsTo g).image_subset

theorem image_image (g h : G) {S : Set ℂ} (hS : S ⊆ Ω) :
    T g '' (T h '' S) = T (g * h) '' S := by
  rw [Set.image_image]
  exact image_congr fun z hz => (hT.map_mul g h z (hS hz)).symm

theorem image_one {S : Set ℂ} (hS : S ⊆ Ω) : T 1 '' S = S := by
  conv_rhs => rw [← image_id S]
  exact image_congr fun z hz => hT.map_one z (hS hz)

theorem measurableSet_image (g : G) {S : Set ℂ} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) :
    MeasurableSet (T g '' S) :=
  hS.image_of_continuousOn_injOn ((hT.isAutomorphy g).differentiableOn.continuousOn.mono hSΩ)
    ((hT.isAutomorphy g).injOn.mono hSΩ)

theorem volume_image_eq_zero (g : G) {S : Set ℂ} (hSΩ : S ⊆ Ω) (hS : volume S = 0) :
    volume (T g '' S) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (fun _ hw => ((hT.differentiableAt g (hSΩ hw)).restrictScalars ℝ).differentiableWithinAt) hS

/-- Disjointness of the translates of a wandering set. -/
theorem aedisjoint_image {F : Set ℂ} (hFΩ : F ⊆ Ω) (hw : IsWandering T F) :
    Pairwise fun g g' => AEDisjoint volume (T g '' F) (T g' '' F) := by
  intro g g' hne
  have h : g'⁻¹ * g ≠ 1 := fun h => hne (inv_mul_eq_one.1 h).symm
  have e : T g '' F ∩ T g' '' F = T g' '' (T (g'⁻¹ * g) '' F ∩ F) := by
    rw [(hT.isAutomorphy g').injOn.image_inter (hT.subset_image _ hFΩ) hFΩ,
      hT.image_image g' _ hFΩ, mul_inv_cancel_left]
  rw [AEDisjoint, e]
  exact hT.volume_image_eq_zero g' (inter_subset_right.trans hFΩ) (hw _ h)

/-- The restriction of the action to a subgroup. -/
theorem subgroup (H : Subgroup G) : IsHolomorphicAction (fun k : H => T k) Ω where
  isOpen := hT.isOpen
  isAutomorphy k := hT.isAutomorphy k
  map_one := hT.map_one
  map_mul g h := hT.map_mul g h

theorem aedisjoint_image_subgroup {H : Subgroup G} {D : Set ℂ} (hDΩ : D ⊆ Ω)
    (hw : IsWandering (fun k : H => T k) D) {k k' : H} (hne : k ≠ k') :
    AEDisjoint volume (T k '' D) (T k' '' D) :=
  (hT.subgroup H).aedisjoint_image hDΩ hw hne

/-- A change of variable by an element of the group. -/
theorem setLIntegral_image (g : G) {S : Set ℂ} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    (h : ℂ → ℝ≥0∞) : ∫⁻ z in T g '' S, h z =
      ∫⁻ z in S, ENNReal.ofReal (Complex.normSq (deriv (T g) z)) * h (T g z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (T g) z)).restrictScalars ℝ)
    (fun z hz => ((hT.differentiableAt g (hSΩ hz)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) ((hT.isAutomorphy g).injOn.mono hSΩ) h]
  refine setLIntegral_congr_fun hS fun z _ => ?_
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- A change of variable by an element of the group, for integrals with values in a normed
space. -/
theorem setIntegral_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : G)
    {S : Set ℂ} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) (h : ℂ → E) :
    ∫ z in T g '' S, h z = ∫ z in S, Complex.normSq (deriv (T g) z) • h (T g z) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (T g) z)).restrictScalars ℝ)
    (fun z hz => ((hT.differentiableAt g (hSΩ hz)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) ((hT.isAutomorphy g).injOn.mono hSΩ) h]
  refine setIntegral_congr_fun hS fun z _ => ?_
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]

section Unfold

variable [Countable G] {H : Subgroup G} {ι : Type*} [Countable ι] {s : ι → G} {D F : Set ℂ}
  (hs : Bijective fun p : H × ι => (p.1 : G) * s p.2) (hD : MeasurableSet D) (hDΩ : D ⊆ Ω)
  (hDw : IsWandering (fun k : H => T k) D) (hF : MeasurableSet F) (hFΩ : F ⊆ Ω)
include hD hDΩ hF hFΩ

omit [Countable G] in
theorem nullMeasurableSet_inter_image (g g' : G) :
    NullMeasurableSet (T g '' D ∩ T g' '' F) volume :=
  ((hT.measurableSet_image g hD hDΩ).inter (hT.measurableSet_image g' hF hFΩ)).nullMeasurableSet

omit [Countable G] hD hF in
/-- A piece of a translate of `F` in a translate of `D` is carried into `D`. -/
theorem image_inter_eq (k g : G) :
    T k '' (T k⁻¹ '' D ∩ T g '' F) = D ∩ T (k * g) '' F := by
  rw [(hT.isAutomorphy k).injOn.image_inter (hT.subset_image _ hDΩ) (hT.subset_image _ hFΩ),
    hT.image_image k _ hDΩ, mul_inv_cancel, hT.image_one hDΩ, hT.image_image k _ hFΩ]

include hs

omit [Countable G] [Countable ι] hD hDΩ hF hFΩ hT in
theorem iUnion_coset : ⋃ g, T g '' F = ⋃ p : H × ι, T (p.1 * s p.2) '' F :=
  (hs.surjective.iUnion_comp fun g => T g '' F).symm

variable (hw : IsWandering T F)
include hw

omit [Countable G] [Countable ι] hD hDΩ hF in
theorem aedisjoint_coset : Pairwise fun p q : H × ι =>
    AEDisjoint volume (D ∩ T (p.1 * s p.2) '' F) (D ∩ T (q.1 * s q.2) '' F) :=
  fun _ _ hne => (hT.aedisjoint_image hFΩ hw (hs.injective.ne hne)).mono inter_subset_right
    inter_subset_right

include hDw

/-- **Unfolding a non-negative density.**  For a density invariant under `H` that vanishes
outside the translates of `D` by `H`, the sum over the cosets of its integrals over translates of
`F` is its integral over the part of `D` covered by all translates of `F`. -/
theorem tsum_lintegral_translate {h : ℂ → ℝ≥0∞}
    (hinv : ∀ k ∈ H, ∀ᵐ z, z ∈ Ω → ENNReal.ofReal (Complex.normSq (deriv (T k) z)) * h (T k z) = h z)
    (hsupp : ∀ᵐ z, z ∈ Ω → h z ≠ 0 → z ∈ ⋃ k : H, T k '' D) :
    ∑' i, ∫⁻ z in T (s i) '' F, h z = ∫⁻ z in D ∩ ⋃ g, T g '' F, h z := by
  rw [iUnion_coset hs, inter_iUnion, lintegral_iUnion₀
    (fun p : H × ι => (hD.inter (hT.measurableSet_image _ hF hFΩ)).nullMeasurableSet)
    (hT.aedisjoint_coset hs hFΩ hw), ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun i => ?_
  have hU : MeasurableSet (⋃ k : H, T k '' D) :=
    .iUnion fun k => hT.measurableSet_image _ hD hDΩ
  have hA := hT.measurableSet_image (s i) hF hFΩ
  calc ∫⁻ z in T (s i) '' F, h z
      = ∫⁻ z in T (s i) '' F, (⋃ k : H, T k '' D).indicator h z := by
        refine setLIntegral_congr_fun_ae hA ?_
        filter_upwards [hsupp] with z hz hzA
        by_cases hzU : z ∈ ⋃ k : H, T k '' D
        · rw [indicator_of_mem hzU]
        · rw [indicator_of_notMem hzU]
          by_contra h0
          exact hzU (hz (hT.subset_image _ hFΩ hzA) h0)
    _ = ∫⁻ z in ⋃ k : H, T (k : G)⁻¹ '' D ∩ T (s i) '' F, h z := by
        rw [setLIntegral_indicator hU, ← iUnion_inter]
        congr 3
        exact ((inv_surjective (G := H)).iUnion_comp fun k => T (k : G) '' D).symm
    _ = ∑' k : H, ∫⁻ z in T (k : G)⁻¹ '' D ∩ T (s i) '' F, h z :=
        lintegral_iUnion₀ (fun k => hT.nullMeasurableSet_inter_image hD hDΩ hF hFΩ _ _)
          (fun k k' hne => (hT.aedisjoint_image_subgroup hDΩ hDw
            (inv_injective.ne hne)).mono inter_subset_left inter_subset_left) h
    _ = ∑' k : H, ∫⁻ z in D ∩ T (k * s i) '' F, h z := by
        refine tsum_congr fun k => ?_
        rw [← hT.image_inter_eq hDΩ hFΩ, hT.setLIntegral_image _
          ((hT.measurableSet_image _ hD hDΩ).inter hA)
          (inter_subset_left.trans (hT.subset_image _ hDΩ))]
        refine setLIntegral_congr_fun_ae ((hT.measurableSet_image _ hD hDΩ).inter hA) ?_
        filter_upwards [hinv _ k.2] with z hz hzS
        exact (hz (hT.subset_image _ hDΩ hzS.1)).symm

/-- **Unfolding an integrable density**: the same for densities with values in a normed
space. -/
theorem hasSum_integral_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℂ → E}
    (hinv : ∀ k ∈ H, ∀ᵐ z, z ∈ Ω → Complex.normSq (deriv (T k) z) • h (T k z) = h z)
    (hsupp : ∀ᵐ z, z ∈ Ω → h z ≠ 0 → z ∈ ⋃ k : H, T k '' D) (hi : IntegrableOn h D)
    (hiF : ∀ i, IntegrableOn h (T (s i) '' F)) :
    HasSum (fun i => ∫ z in T (s i) '' F, h z) (∫ z in D ∩ ⋃ g, T g '' F, h z) := by
  have hm : ∀ p : H × ι, NullMeasurableSet (D ∩ T (p.1 * s p.2) '' F) volume :=
    fun p => (hD.inter (hT.measurableSet_image _ hF hFΩ)).nullMeasurableSet
  have htot := hasSum_integral_iUnion_ae (f := h) hm (hT.aedisjoint_coset hs hFΩ hw)
    (hi.mono_set (iUnion_subset fun _ => inter_subset_left))
  rw [← inter_iUnion, ← iUnion_coset hs] at htot
  refine ((Equiv.prodComm ι H).hasSum_iff.2 htot).prod_fiberwise fun i => ?_
  have hU : MeasurableSet (⋃ k : H, T k '' D) :=
    .iUnion fun k => hT.measurableSet_image _ hD hDΩ
  have hA := hT.measurableSet_image (s i) hF hFΩ
  have hfib := hasSum_integral_iUnion_ae (f := h)
    (fun k : H => hT.nullMeasurableSet_inter_image hD hDΩ hF hFΩ (k : G)⁻¹ (s i))
    (fun k k' hne => (hT.aedisjoint_image_subgroup hDΩ hDw
      (inv_injective.ne hne)).mono inter_subset_left inter_subset_left)
    ((hiF i).mono_set (iUnion_subset fun _ => inter_subset_right))
  have hval : ∫ z in ⋃ k : H, T (k : G)⁻¹ '' D ∩ T (s i) '' F, h z =
      ∫ z in T (s i) '' F, h z := by
    rw [← iUnion_inter,
      show (⋃ k : H, T (k : G)⁻¹ '' D) = ⋃ k : H, T k '' D from
        (inv_surjective (G := H)).iUnion_comp fun k => T (k : G) '' D,
      inter_comm, ← setIntegral_indicator hU]
    refine setIntegral_congr_ae hA ?_
    filter_upwards [hsupp] with z hz hzA
    by_cases hzU : z ∈ ⋃ k : H, T k '' D
    · rw [indicator_of_mem hzU]
    · rw [indicator_of_notMem hzU]
      by_contra h0
      exact hzU (hz (hT.subset_image _ hFΩ hzA) (Ne.symm h0))
  rw [hval] at hfib
  refine hfib.congr_fun fun k => ?_
  change ∫ z in D ∩ T (k * s i) '' F, h z = _
  rw [← hT.image_inter_eq hDΩ hFΩ, hT.setIntegral_image _
    ((hT.measurableSet_image _ hD hDΩ).inter hA)
    (inter_subset_left.trans (hT.subset_image _ hDΩ))]
  refine setIntegral_congr_ae ((hT.measurableSet_image _ hD hDΩ).inter hA) ?_
  filter_upwards [hinv _ k.2] with z hz hzS
  exact hz (hT.subset_image _ hDΩ hzS.1)

end Unfold

end IsHolomorphicAction

end Kleinian.PoincareSeries
