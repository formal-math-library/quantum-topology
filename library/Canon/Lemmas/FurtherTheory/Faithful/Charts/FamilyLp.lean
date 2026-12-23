/-
A smooth family of functions is a smooth map into the integrable functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.RestrictFamily
import Mathlib.MeasureTheory.Function.Holder

/-!
# Families of functions as maps into `Lp`

For a measure on a compact set, a family of functions that is smooth in all variables is a smooth
map from the parameters to `Lp`, and multiplication with a family of linear maps is a smooth family
of bounded operators.

## Main results

* `FurtherTheory.Faithful.exists_contDiffOn_Lp`: families of vectors.
* `FurtherTheory.Faithful.exists_contDiffOn_mul`: families of multiplication operators.
-/

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace FurtherTheory.Faithful

universe u v

variable {X : Type v} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] {K : Set X}
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Continuous functions on a compact set, as elements of `Lp`. -/
theorem exists_toLp_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompactSpace K]
    (hμ : ∀ᵐ z ∂μ, z ∈ K) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ Φ : C(K, E) →L[ℝ] Lp E p μ, ∀ g, ∀ᵐ z ∂μ, ∃ hz : z ∈ K, Φ g z = g ⟨z, hz⟩ := by
  have hK : MeasurableSet K := (isCompact_iff_compactSpace.2 ‹_›).measurableSet
  have hv : ∀ (g : C(K, E)) (z : K), extend Subtype.val g 0 (z : X) = g z := fun g z =>
    Subtype.val_injective.extend_apply _ _ _
  have hm : ∀ g : C(K, E), MemLp (extend Subtype.val g 0) p μ := fun g =>
    MemLp.of_bound (((MeasurableEmbedding.subtype_coe hK).stronglyMeasurable_extend
      g.continuous.stronglyMeasurable stronglyMeasurable_zero).aestronglyMeasurable) ‖g‖
      (hμ.mono fun z hz => (hv g ⟨z, hz⟩).symm ▸ g.norm_coe_le_norm _)
  have he : ∀ g, ∀ᵐ z ∂μ, ∃ hz : z ∈ K, (hm g).toLp _ z = g ⟨z, hz⟩ := fun g => by
    filter_upwards [(hm g).coeFn_toLp, hμ] with z h1 h2
    exact ⟨h2, h1.trans (hv g ⟨z, h2⟩)⟩
  let Φ : C(K, E) →ₗ[ℝ] Lp E p μ :=
    { toFun := fun g => (hm g).toLp _
      map_add' := fun g g' => Lp.ext (by
        filter_upwards [he g, he g', he (g + g'), Lp.coeFn_add ((hm g).toLp _) ((hm g').toLp _)]
          with z ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩ h4
        rw [h3, h4, Pi.add_apply, h1, h2]
        rfl)
      map_smul' := fun c g => Lp.ext (by
        filter_upwards [he g, he (c • g), Lp.coeFn_smul c ((hm g).toLp _)] with z ⟨_, h1⟩ ⟨_, h2⟩ h3
        rw [h2, RingHom.id_apply, h3, Pi.smul_apply, h1]
        rfl) }
  refine ⟨Φ.mkContinuous (measureUnivNNReal μ ^ p.toReal⁻¹ : ℝ) fun g => ?_, he⟩
  exact Lp.norm_le_of_ae_bound (norm_nonneg g) ((he g).mono fun z ⟨_, hz⟩ =>
    hz ▸ g.norm_coe_le_norm _)

variable [NormedSpace ℝ X] {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set P} {Ω : Set X}

/-- **A smooth family of functions is a smooth map into `Lp`.** -/
theorem exists_contDiffOn_Lp (hK : IsCompact K) (hμ : ∀ᵐ z ∂μ, z ∈ K) (hU : IsOpen U)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {F : P → X → E} (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ Ω))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ G : P → Lp E p μ, ContDiffOn ℝ ∞ G U ∧ ∀ q ∈ U, G q =ᵐ[μ] F q := by
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨Φ, hΦ⟩ := exists_toLp_extend (E := E) hμ p
  refine ⟨fun q => Φ (restrictFamily K F q),
    Φ.contDiff.comp_contDiffOn (contDiffOn_restrictFamily hF hU hΩ hKΩ), fun q hq => ?_⟩
  filter_upwards [hΦ (restrictFamily K F q)] with z ⟨hz, h⟩
  rw [h, restrictFamily_apply (continuousOn_member hF.continuousOn hKΩ hq)]

/-- **Multiplication with a smooth family is a smooth family of operators.** -/
theorem exists_contDiffOn_mul {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (hK : IsCompact K) (hμ : ∀ᵐ z ∂μ, z ∈ K) (hU : IsOpen U) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {F : P → X → V →L[ℂ] V} (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ Ω)) :
    ∃ M : P → Lp V 2 μ →L[ℂ] Lp V 2 μ, ContDiffOn ℝ ∞ M U ∧
      ∀ q ∈ U, ∀ f, M q f =ᵐ[μ] fun z => F q z (f z) := by
  obtain ⟨G, hG, hGF⟩ := exists_contDiffOn_Lp hK hμ hU hΩ hKΩ hF ∞
  refine ⟨fun q => (ContinuousLinearMap.id ℂ (V →L[ℂ] V)).holderL μ ∞ 2 2 (G q), ?_,
    fun q hq f => ?_⟩
  · exact (((ContinuousLinearMap.id ℂ (V →L[ℂ] V)).holderL μ ∞ 2
      2).restrictScalars ℝ).contDiff.comp_contDiffOn hG
  · filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2)
      (ContinuousLinearMap.id ℂ (V →L[ℂ] V)) (G q) f, hGF q hq] with z h1 h2
    rw [← h2]
    exact h1

end FurtherTheory.Faithful
