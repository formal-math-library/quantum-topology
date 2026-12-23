/-
The law of the relator modulo the centre.
-/
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.WittenVolume.CentreFree
import Canon.Lemmas.WittenVolume.CommutatorLaw
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The law of a product of commutators modulo the centre

Let `G` be a compact connected group with a faithful matrix representation and `g ≥ 2`.  On the
quotient by the centre the degrees of the irreducible representations have summable inverse
squares, so the series of the law of the product of `g` commutators of uniform elements is
bounded, and the law is at most a multiple of Haar measure.  So the product of `g` commutators
falls into a set invariant under the centre with probability at most a constant times its measure.

## Main results

* `WittenVolume.integral_commutatorMap_le`: the bound on averages.
* `WittenVolume.exists_measure_commutatorMap_preimage_le`: the bound modulo the centre.
* `LieGroup.exists_measure_commutatorMap_preimage_le`: the bound for a compact connected Lie
  group.
-/

open Matrix MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace Manifold ContDiff

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {m : Type*} [Fintype m] [DecidableEq m] (ι : G →* Matrix m m ℂ) (hι : Continuous ι)
  (hinj : Function.Injective ι)

section System

variable {J : Type*} {d : J → ℕ} {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ}
  (hπ : IsIrrepSystem π) (hsum : Summable fun j => ((d j : ℝ) ^ 2)⁻¹)

include ι hι hinj hπ hsum in
/-- For `g ≥ 2` the average of a nonnegative continuous function of the product of `g`
commutators is at most `∑ d ^ (-2)` times its integral. -/
theorem integral_commutatorMap_le {g : ℕ} (hg : 2 ≤ g) (t : C(G, ℝ)) (ht : ∀ z, 0 ≤ t z) :
    ∫ x, t (commutatorMap g x) ∂pairMeasure μ g ≤ (∑' j, ((d j : ℝ) ^ 2)⁻¹) * ∫ z, t z ∂μ := by
  let tc : C(G, ℂ) := ⟨fun z => (t z : ℂ), Complex.continuous_ofReal.comp t.continuous⟩
  have ht' : Integrable t μ :=
    t.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (hasSum_inner_lawLp μ hπ hsum (by omega : 1 ≤ g) tc)
  rw [← integral_commutatorMap_eq_inner μ ι hι hinj hπ hsum (by omega) tc] at h
  have hb : ∀ j, ‖(lawCoeff d g j : ℂ) * ∫ z, conj (π j z).trace * tc z ∂μ‖ ≤
      ((d j : ℝ) ^ 2)⁻¹ * ∫ z, t z ∂μ := fun j => by
    have hd : (1 : ℝ) ≤ d j := Nat.one_le_cast.2 (hπ.irrep j).pos
    have hi : ‖∫ z, conj (π j z).trace * tc z ∂μ‖ ≤ d j * ∫ z, t z ∂μ := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (ht'.const_mul _) (.of_forall fun z => ?_)
      rw [norm_mul, RCLike.norm_conj, show ‖tc z‖ = t z by simp [tc, abs_of_nonneg (ht z)]]
      exact mul_le_mul_of_nonneg_right (norm_trace_le (hπ.irrep j).continuous z) (ht z)
    rw [norm_mul, Complex.norm_real, lawCoeff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg ht)
    rw [div_mul_eq_mul_div, ← sq, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hd (by omega)
  rw [← tsum_mul_right]
  refine le_trans ?_ (tsum_of_norm_bounded (hsum.mul_right _).hasSum hb)
  rw [h.tsum_eq, show (fun x => tc (commutatorMap g x)) =
    fun x => ((t (commutatorMap g x) : ℝ) : ℂ) from rfl, integral_complex_ofReal,
    Complex.norm_real]
  exact Real.le_norm_self _

include ι hι hinj hπ hsum in
/-- For `g ≥ 2` the product of `g` commutators falls into a closed set with probability at most
`∑ d ^ (-2)` times its measure. -/
theorem measure_commutatorMap_preimage_le_of_isClosed {g : ℕ} (hg : 2 ≤ g) {F : Set G}
    (hF : IsClosed F) : pairMeasure μ g (commutatorMap g ⁻¹' F) ≤
      ENNReal.ofReal (∑' j, ((d j : ℝ) ^ 2)⁻¹) * μ F := by
  set C := ∑' j, ((d j : ℝ) ^ 2)⁻¹
  have hf := (continuous_commutatorMap (G := G) g).measurable
  rw [← Measure.map_apply hf hF.measurableSet]
  refine le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF _)
    (ENNReal.Tendsto.const_mul (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ)
      (Or.inr ENNReal.ofReal_ne_top)) fun k => ?_
  let t : C(G, ℝ) :=
    ⟨fun z => (hF.apprSeq k z : ℝ), NNReal.continuous_coe.comp (hF.apprSeq k).continuous⟩
  have hint : ∀ ν : Measure G, IsFiniteMeasure ν → Integrable (fun z => (hF.apprSeq k z : ℝ)) ν :=
    fun ν _ => t.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [lintegral_coe_eq_integral _ (hint _ inferInstance),
    lintegral_coe_eq_integral _ (hint _ inferInstance),
    ← ENNReal.ofReal_mul (tsum_nonneg fun j => by positivity),
    integral_map (f := fun z => (hF.apprSeq k z : ℝ)) hf.aemeasurable
      t.continuous.aestronglyMeasurable]
  exact ENNReal.ofReal_le_ofReal
    (integral_commutatorMap_le μ ι hι hinj hπ hsum hg t fun z => NNReal.coe_nonneg _)

end System

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A homomorphism commutes with the product of the commutators. -/
theorem map_commutatorMap {H : Type*} [Group H] (f : G →* H) {g : ℕ} (x : Fin g → G × G) :
    f (commutatorMap g x) = commutatorMap g fun j => (f (x j).1, f (x j).2) := by
  simp [commutatorMap, map_list_prod, List.map_ofFn, Function.comp_def]

include ι hι hinj in
/-- **The law of the relator modulo the centre.** For `g ≥ 2` the product of `g` commutators of
uniform elements of a compact connected group of matrices falls into a set invariant under the
centre with probability at most a constant times the measure of the set. -/
theorem exists_measure_commutatorMap_preimage_le [PreconnectedSpace G] {g : ℕ} (hg : 2 ≤ g) :
    ∃ C : ℝ≥0, ∀ N : Set G, MeasurableSet N →
      (∀ z ∈ Subgroup.center G, ∀ x ∈ N, x * z ∈ N) →
        pairMeasure μ g (commutatorMap g ⁻¹' N) ≤ C * μ N := by
  have : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let Q := G ⧸ Subgroup.center G
  let q : G →* Q := QuotientGroup.mk' (Subgroup.center G)
  borelize Q
  have hq : Continuous q := continuous_quotient_mk'
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective _
  let ν : Measure Q := μ.map q
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hq.aemeasurable
  have : ν.IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map q.toMulHom hq.measurable hqs
  have : ν.IsMulRightInvariant := by
    refine ⟨fun y => ?_⟩
    obtain ⟨a, rfl⟩ := hqs y
    rw [Measure.map_map (measurable_mul_const _) hq.measurable]
    conv_rhs => rw [show ν = (μ.map (· * a)).map q by rw [map_mul_right_eq_self],
      Measure.map_map hq.measurable (measurable_mul_const _)]
    exact congrArg (μ.map) (funext fun z => (map_mul q z a).symm)
  obtain ⟨k, ρ, hρ, hker⟩ := exists_monoidHom_ker_eq_center hι hinj
  let σ : Q →* Matrix (Fin k) (Fin k) ℂ := QuotientGroup.lift _ ρ hker.ge
  have hσ : Continuous σ := hρ.quotient_liftOn' _
  have hσinj : Function.Injective σ := (MonoidHom.ker_eq_bot_iff σ).1 <| by
    rw [QuotientGroup.ker_lift, hker, QuotientGroup.map_mk'_self]
  have : PreconnectedSpace Q := ⟨hqs.range_eq ▸ isPreconnected_range hq⟩
  obtain ⟨J, d, π, hπ⟩ := exists_irrepSystem (G := Q)
  have hsum : Summable fun j => ((d j : ℝ) ^ 2)⁻¹ :=
    hπ.summable_inv_pow_degree_of_center_eq_bot hσ hσinj
      (center_quotient_center_eq_bot hι hinj) le_rfl
  refine ⟨(∑' j, ((d j : ℝ) ^ 2)⁻¹).toNNReal, fun N hN hsat => ?_⟩
  have hf := (continuous_commutatorMap (G := G) g).measurable
  rw [← Measure.map_apply hf hN, hN.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
  refine iSup₂_le fun K hKN => iSup_le fun hK => ?_
  have hsub : q ⁻¹' (q '' K) ⊆ N := fun x ⟨y, hy, hyx⟩ => by
    have h := hsat _ (QuotientGroup.eq.1 hyx) y (hKN hy)
    rwa [mul_inv_cancel_left] at h
  have hF : IsClosed (q '' K) := (hK.image hq).isClosed
  refine (measure_mono (Set.subset_preimage_image q K)).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (measure_mono hsub))
  rw [Measure.map_apply hf (hq.measurable hF.measurableSet),
    ← Measure.map_apply hq.measurable hF.measurableSet]
  refine le_trans (le_of_eq ?_)
    (measure_commutatorMap_preimage_le_of_isClosed ν σ hσ hσinj hπ hsum hg hF)
  have hmp : MeasurePreserving (fun (x : Fin g → G × G) (j : Fin g) => (q (x j).1, q (x j).2))
      (pairMeasure μ g) (pairMeasure ν g) :=
    measurePreserving_pi _ _ fun _ => (hq.measurable.measurePreserving μ).prod
      (hq.measurable.measurePreserving μ)
  rw [← hmp.measure_preimage
    ((continuous_commutatorMap g).measurable hF.measurableSet).nullMeasurableSet]
  refine congrArg (pairMeasure μ g) ?_
  ext x
  simp only [Set.mem_preimage, map_commutatorMap]

end WittenVolume

open WittenVolume in
/-- For `g ≥ 2` the product of `g` commutators of uniform elements of a compact connected Lie group
falls into a set invariant under the centre with probability at most a constant times the measure
of the set. -/
theorem LieGroup.exists_measure_commutatorMap_preimage_le (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] [PreconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {g : ℕ} (hg : 2 ≤ g) :
    ∃ C : ℝ≥0, ∀ N : Set G, MeasurableSet N →
      (∀ z ∈ Subgroup.center G, ∀ x ∈ N, x * z ∈ N) →
        pairMeasure μ g (commutatorMap g ⁻¹' N) ≤ C * μ N := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ι, hι, hinj, -⟩ := LieGroup.exists_injective_unitary_representation E G
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have : SecondCountableTopology G :=
    (hι.isClosedEmbedding hinj).isEmbedding.secondCountableTopology
  exact WittenVolume.exists_measure_commutatorMap_preimage_le μ ι hι hinj hg

end
