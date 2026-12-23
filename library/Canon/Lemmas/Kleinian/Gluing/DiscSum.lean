/-
Sums over the discs of a tiled domain and the sum of their series.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscTransfer

/-!
# Sums over the discs

When a tiled domain is up to a null set the union of the translates of finitely many parts, each
meeting no other translate, an integral over the fundamental set is the sum of the integrals over
the fundamental sets of the stabilisers in the parts.  When differentials on several such parts
are carried to one domain, the sum of the series loses exactly the defects of the forms against
it, and so does not increase the mass.

## Main results

* `Kleinian.Gluing.IsPartition.setLIntegral_eq_sum`, `Kleinian.Gluing.IsPartition.setIntegral_eq_sum`:
  integrals over the parts.
* `Kleinian.Gluing.sum_setIntegral_defect_series`: the loss of the sum of the series.
-/

open MeasureTheory Set Filter Topology Function Complex
open Kleinian.PoincareSeries Kleinian.QuadraticDifferential Kleinian.Skinning
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

variable {G ι : Type*} [Group G] {T : G → ℂ → ℂ} {U F : Set ℂ} {W : ι → Set ℂ}
  {K : ι → Subgroup G} {R : ι → Set G}

/-- Open parts of a domain, invariant under subgroups with coset representatives, whose translates
cover up to a null set and meet only if they are one. -/
structure IsPartition (T : G → ℂ → ℂ) (U : Set ℂ) (W : ι → Set ℂ) (K : ι → Subgroup G)
    (R : ι → Set G) : Prop where
  isOpen : ∀ j, IsOpen (W j)
  subset : ∀ j, W j ⊆ U
  mapsTo : ∀ j, ∀ a ∈ K j, MapsTo (T a) (W j) (W j)
  isComplement : ∀ j, Subgroup.IsComplement (K j : Set G) (R j)
  precise : ∀ j k a, (T a '' W j ∩ W k).Nonempty → j = k ∧ a ∈ K j
  cover : ∀ᵐ z, z ∈ U → ∃ j a, z ∈ T a '' W j

omit [Group G] in
private theorem image_split (j : ι) (r : R j) :
    T r '' {z | z ∈ F ∧ T r z ∈ W j} = W j ∩ T r '' F := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwW⟩, rfl⟩
    exact ⟨hwW, w, hw, rfl⟩
  · rintro ⟨hzW, w, hw, rfl⟩
    exact ⟨w, ⟨hw, hzW⟩, rfl⟩

omit [Group G] in
private theorem union_image (j : ι) :
    ⋃ r : R j, W j ∩ T r '' F = W j ∩ ⋃ t ∈ R j, T t '' F := by
  rw [← inter_iUnion, biUnion_eq_iUnion]

namespace IsPartition

variable [Countable G] [Fintype ι] (hP : IsPartition T U W K R) (h : IsTiling T U F)
include hP h

omit [Countable G] [Fintype ι] in
/-- The fundamental set splits by the representative that moves a point into a part. -/
private theorem split :
    (F =ᵐ[volume] ⋃ p : Σ j, R j, {z | z ∈ F ∧ T p.2 z ∈ W p.1}) ∧
    (∀ p : Σ j, R j, MeasurableSet {z | z ∈ F ∧ T p.2 z ∈ W p.1}) ∧
    Pairwise (Function.onFun (AEDisjoint volume)
      fun p : Σ j, R j => {z | z ∈ F ∧ T p.2 z ∈ W p.1}) := by
  refine ⟨?_, fun p => ?_, ?_⟩
  · refine EventuallyLE.antisymm ?_ (iUnion_subset fun p => fun z hz => hz.1).eventuallyLE
    filter_upwards [hP.cover] with z hz hzF
    obtain ⟨j, a, w, hw, rfl⟩ := hz (h.subset hzF)
    obtain ⟨⟨⟨k, hk⟩, r, hr⟩, hkr⟩ := (hP.isComplement j).2 a⁻¹
    refine mem_iUnion.2 ⟨⟨j, r, hr⟩, hzF, ?_⟩
    have hwU := hP.subset j hw
    have hr' : r = k⁻¹ * a⁻¹ := eq_inv_mul_of_mul_eq hkr
    show T r (T a w) ∈ W j
    rw [← h.map_mul _ _ w hwU, hr', inv_mul_cancel_right]
    exact hP.mapsTo j _ (inv_mem hk) hw
  · exact (h.measurableSet.inter
      ((h.differentiableOn _).continuousOn.isOpen_inter_preimage h.isOpen
        (hP.isOpen p.1)).measurableSet).congr (by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, h.subset hz.1, hz.2⟩⟩)
  · rintro ⟨j, r, hr⟩ ⟨k, r', hr'⟩ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun z hz hz' => hne ?_)
    have hzU := h.subset hz.1
    obtain ⟨rfl, ha⟩ := hP.precise j k (r' * r⁻¹) ⟨T r' z, ⟨T r z, hz.2, by
      rw [← h.map_mul _ _ z hzU, inv_mul_cancel_right]⟩, hz'.2⟩
    obtain rfl : r' = r := by
      have := (hP.isComplement j).1 (a₁ := (⟨r' * r⁻¹, ha⟩, ⟨r, hr⟩))
        (a₂ := (⟨1, (K j).one_mem⟩, ⟨r', hr'⟩)) (by simp)
      exact (congrArg (fun p => (p.2 : G)) this).symm
    rfl

/-- **An invariant density over the parts.** -/
theorem setLIntegral_eq_sum {f : ℂ → ℝ≥0∞}
    (hf : ∀ a, ∀ z ∈ U, ENNReal.ofReal (normSq (deriv (T a) z)) * f (T a z) = f z) :
    ∫⁻ z in F, f z = ∑ j, ∫⁻ z in W j ∩ ⋃ t ∈ R j, T t '' F, f z := by
  obtain ⟨hae, hm, hd⟩ := hP.split h
  rw [setLIntegral_congr hae, lintegral_iUnion₀ (fun p => (hm p).nullMeasurableSet) hd,
    ENNReal.tsum_sigma', tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← union_image (W := W) (R := R) (T := T) (F := F) j, lintegral_iUnion₀
    (fun r : R j => ((hP.isOpen j).measurableSet.inter
      (h.measurableSet_image _ h.measurableSet h.subset)).nullMeasurableSet)
    fun r r' hne => (h.aedisjoint (Subtype.coe_ne_coe.2 hne)).mono inter_subset_right
      inter_subset_right]
  refine tsum_congr fun r => ?_
  rw [← image_split (W := W) (R := R) (T := T) (F := F) j r, h.isHolomorphicAction.setLIntegral_image _ (hm ⟨j, r⟩)
    fun z hz => h.subset hz.1]
  exact setLIntegral_congr_fun (hm ⟨j, r⟩) fun z hz => (hf _ z (h.subset hz.1)).symm

/-- **The pairing over the parts.** -/
theorem setIntegral_eq_sum {μ φ : ℂ → ℂ}
    (hμ : ∀ a, ∀ᵐ z, z ∈ U → μ (T a z) * conj (deriv (T a) z) = μ z * deriv (T a) z)
    (hφ : ∀ a, ∀ z ∈ U, pullback (T a) φ z = φ z) (hi : IntegrableOn (fun z => μ z * φ z) F)
    (hiW : ∀ j, IntegrableOn (fun z => μ z * φ z) (W j ∩ ⋃ t ∈ R j, T t '' F)) :
    ∫ z in F, μ z * φ z = ∑ j, ∫ z in W j ∩ ⋃ t ∈ R j, T t '' F, μ z * φ z := by
  obtain ⟨hae, hm, hd⟩ := hP.split h
  have h1 := hasSum_integral_iUnion_ae (fun p => (hm p).nullMeasurableSet) hd
    (hi.congr_set_ae hae.symm)
  rw [← setIntegral_congr_set hae] at h1
  have h2 : ∀ j, HasSum (fun r : R j => ∫ z in W j ∩ T r '' F, μ z * φ z)
      (∫ z in W j ∩ ⋃ t ∈ R j, T t '' F, μ z * φ z) := fun j => by
    have := hasSum_integral_iUnion_ae (f := fun z => μ z * φ z)
      (fun r : R j => ((hP.isOpen j).measurableSet.inter
        (h.measurableSet_image _ h.measurableSet h.subset)).nullMeasurableSet)
      (fun r r' hne => (h.aedisjoint (Subtype.coe_ne_coe.2 hne)).mono inter_subset_right
        inter_subset_right) (by rw [union_image (W := W) (R := R) (T := T) (F := F) j]; exact hiW j)
    rwa [union_image (W := W) (R := R) (T := T) (F := F) j] at this
  refine (h1.sigma fun j => ?_).unique (hasSum_fintype _)
  refine (h2 j).congr_fun fun r => ?_
  rw [← image_split (W := W) (R := R) (T := T) (F := F) j r, h.isHolomorphicAction.setIntegral_image _ (hm ⟨j, r⟩)
    fun z hz => h.subset hz.1]
  refine setIntegral_congr_ae (hm ⟨j, r⟩) ?_
  filter_upwards [hμ r] with z hz hzF
  rw [← hφ r z (h.subset hzF.1), pullback, Complex.real_smul,
    Complex.normSq_eq_conj_mul_self]
  linear_combination -(φ (T r z) * deriv (T r) z) * hz (h.subset hzF.1)

end IsPartition

variable {G' : Type*} [Group G'] [Countable G'] {T' : G' → ℂ → ℂ} {U' F' : Set ℂ} [Fintype ι]
  {H : ι → Type*} [∀ j, Group (H j)] [∀ j, Countable (H j)] {S : ∀ j, H j → ℂ → ℂ}
  {V D : ι → Set ℂ} (d : ∀ j, DiscTransfer (S j) (V j) T' U') {φ : ι → ℂ → ℂ}
  (hS : ∀ j, IsTiling (S j) (V j) (D j)) (hT' : IsTiling T' U' F')
  (hφ : ∀ j, φ j ∈ invariantDifferentials (S j) (V j) (D j))
  (hi : ∀ j, IntegrableOn (φ j) ((d j).sourceSet (D j)))
include hS hT' hφ hi

/-- **The loss of the sum of the series** is the sum of the defects of the forms against it. -/
theorem sum_setIntegral_defect_series :
    ∑ j, ∫ z in (d j).targetSet F', defect (∑ k, (d k).series (φ k)) ((d j).pulled (φ j)) z =
      ∑ j, mass (φ j) ((d j).sourceSet (D j)) - mass (∑ k, (d k).series (φ k)) F' := by
  classical
  set θ := ∑ k, (d k).series (φ k)
  have hmem := fun k => (d k).series_mem (hS k) hT' (hφ k) (hi k)
  have hθ : θ ∈ invariantDifferentials T' U' F' := Submodule.sum_mem _ fun k _ => hmem k
  set θ' : ℂ → ℂ := U'.piecewise θ 0
  have hθ'm : Measurable θ' :=
    hθ.1.continuousOn.measurable_piecewise continuousOn_const hT'.isOpen.measurableSet
  set μ : ℂ → ℂ := fun z => conj (θ' z / (‖θ' z‖ : ℂ))
  have hμm : Measurable μ := Complex.continuous_conj.measurable.comp
    (hθ'm.div (Complex.measurable_ofReal.comp hθ'm.norm))
  have hμ : ∀ z ∈ U', μ z = conj (θ z / (‖θ z‖ : ℂ)) := fun z hz => by
    simp only [μ, θ', piecewise_eq_of_mem _ _ _ hz]
  have hμb : ∀ z, ‖μ z‖ ≤ 1 := fun z => norm_phase_le θ' z
  have hμT : ∀ g, ∀ᵐ z, z ∈ U' →
      μ (T' g z) * conj (deriv (T' g) z) = μ z * deriv (T' g) z := fun g =>
    ae_of_all _ fun z hz => by
      rw [hμ _ (hT'.mapsTo g hz), hμ z hz]
      exact hT'.isHolomorphicAction.phase_mul_conj_deriv hz (hθ.2.2.1 g z hz)
  have hmul : ∀ {f : ℂ → ℂ} {A : Set ℂ}, IntegrableOn f A →
      IntegrableOn (fun z => μ z * f z) A := fun {f A} hf =>
    hf.bdd_mul hμm.aestronglyMeasurable (c := 1) (ae_of_all _ hμb)
  have hdual : ∫ z in F', μ z * θ z =
      ∑ j, ∫ z in (d j).targetSet F', μ z * (d j).pulled (φ j) z := by
    simp only [θ, Finset.sum_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun k _ => hmul (hmem k).2.1]
    exact Finset.sum_congr rfl fun k _ => (d k).setIntegral_mul_series (hS k) hT' (hφ k) (hi k)
      hμm.aestronglyMeasurable.restrict (ae_of_all _ fun z _ => hμb z) hμT
  have hmassθ : ∫ z in F', μ z * θ z = (mass θ F' : ℂ) := by
    rw [mass, ← integral_complex_ofReal]
    refine setIntegral_congr_fun hT'.measurableSet fun z hz => ?_
    rw [hμ z (hT'.subset hz)]
    rcases eq_or_ne (θ z) 0 with h0 | h0
    · simp [h0]
    have hn : (‖θ z‖ : ℂ) ≠ 0 := by simpa using h0
    rw [map_div₀, conj_ofReal, div_mul_eq_mul_div, div_eq_iff hn, mul_comm,
      ← normSq_eq_conj_mul_self.trans (mul_comm _ _), normSq_eq_norm_sq, sq]
    push_cast
    rfl
  have hterm : ∀ j, ∫ z in (d j).targetSet F', defect θ ((d j).pulled (φ j)) z =
      mass (φ j) ((d j).sourceSet (D j)) -
        (∫ z in (d j).targetSet F', μ z * (d j).pulled (φ j) z).re := fun j => by
    have hp := (d j).integrableOn_pulled (hS j) hT' (hφ j) (hi j)
    rw [← (d j).mass_pulled (hS j) hT' (hφ j) (hi j), mass,
      ← RCLike.re_eq_complex_re, ← integral_re (hmul hp), ← integral_sub hp.norm (hmul hp).re]
    refine setIntegral_congr_fun ((d j).isTiling_target hT').measurableSet fun z hz => ?_
    show ‖_‖ - _ = ‖_‖ - _
    rw [hμ z ((d j).target_subset hz.1), RCLike.re_eq_complex_re, mul_comm]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, ← re_sum, ← hdual, hmassθ,
    ofReal_re]

/-- The sum of the series does not increase the mass. -/
theorem mass_sum_series_le :
    mass (∑ k, (d k).series (φ k)) F' ≤ ∑ j, mass (φ j) ((d j).sourceSet (D j)) :=
  sub_nonneg.1 <| (sum_setIntegral_defect_series d hS hT' hφ hi) ▸
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => defect_nonneg _ _ _

end Kleinian.Gluing
