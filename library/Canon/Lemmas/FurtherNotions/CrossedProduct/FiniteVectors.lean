/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.Average

/-!
# Vectors of finite type in a representation of a compact group

Let a compact group `G` act linearly and continuously on a Banach space.  The vectors whose
translates span a space of finite dimension are dense: an average of the translates of a vector
over a small neighbourhood of the unit is near the vector, and it is the image of a square
integrable function on `G` under an equivariant map, so it is a limit of the images of functions in
invariant subspaces of finite dimension.  This is the theorem of Peter and Weyl for Banach spaces.

## Main results

* `FurtherNotions.CrossedProduct.dense_finiteVectors`: the vectors of finite type are dense.
-/

open MeasureTheory DomMulAct Topology

namespace FurtherNotions.CrossedProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section translation

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]

/-- The translations `f ↦ f(g⁻¹ ·)` of the square integrable functions on a group. -/
noncomputable def translation : G →* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun g := LinearMap.mkContinuous
    { toFun := fun f => DomMulAct.mk g⁻¹ • f
      map_add' := smul_add _
      map_smul' := fun c f => smul_comm _ c f } 1 fun f => by
        rw [one_mul]
        exact (norm_smul_Lp (DomMulAct.mk g⁻¹) f).le
  map_one' := ContinuousLinearMap.ext fun f => by
    change DomMulAct.mk (1 : G)⁻¹ • f = f
    rw [inv_one, DomMulAct.mk_one, one_smul]
  map_mul' g h := ContinuousLinearMap.ext fun f => by
    change DomMulAct.mk (g * h)⁻¹ • f = DomMulAct.mk g⁻¹ • DomMulAct.mk h⁻¹ • f
    rw [mul_inv_rev, DomMulAct.mk_mul, mul_smul]

/-- The translate of a function by `g` has the value `f(g⁻¹ h)` at almost every `h`. -/
theorem translation_ae_eq (g : G) (f : Lp ℂ 2 μ) :
    translation μ g f =ᵐ[μ] fun h => f (g⁻¹ * h) :=
  smul_Lp_ae_eq (DomMulAct.mk g⁻¹) f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompactSpace G]
  [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
/-- The integral of a square integrable function against a continuous one is linear and bounded
in the first. -/
theorem exists_integralMap {F : G → E} (hF : Continuous F) :
    ∃ I : Lp ℂ 2 μ →L[ℂ] E, ∀ f, I f = ∫ g, f g • F g ∂μ := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  have hm : AEStronglyMeasurable F μ :=
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  have hi : ∀ f : Lp ℂ 2 μ, Integrable f μ := fun f => (Lp.memLp f).integrable one_le_two
  have hs : ∀ f : Lp ℂ 2 μ, Integrable (fun g => f g • F g) μ := fun f =>
    (hi f).smul_bdd C hm (ae_of_all _ fun g => hC _ ⟨g, rfl⟩)
  let L : Lp ℂ 2 μ →ₗ[ℂ] E :=
    { toFun := fun f => ∫ g, f g • F g ∂μ
      map_add' := fun f f' => by
        rw [← integral_add (hs f) (hs f')]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f f'] with g hg
        rw [hg, Pi.add_apply, add_smul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with g hg
        rw [hg, Pi.smul_apply, smul_assoc] }
  have h1 : ∀ f : Lp ℂ 2 μ, ∫ g, ‖f g‖ ∂μ ≤ ‖f‖ := fun f => by
    rw [integral_norm_eq_lintegral_enorm (hi f).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two (hi f).aestronglyMeasurable)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨1, rfl⟩)
  refine ⟨L.mkContinuous C fun f => ?_, fun f => rfl⟩
  calc ‖∫ g, f g • F g ∂μ‖ ≤ ∫ g, ‖f g‖ * C ∂μ :=
        norm_integral_le_of_norm_le ((hi f).norm.mul_const C) (ae_of_all _ fun g => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hC _ ⟨g, rfl⟩) (norm_nonneg _))
    _ ≤ C * ‖f‖ := by
        rw [integral_mul_const, mul_comm]
        exact mul_le_mul_of_nonneg_left (h1 f) hC0

end translation

variable [CompactSpace G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- In a continuous linear representation of a compact group on a Banach space the vectors whose
translates span a space of finite dimension are dense. -/
theorem dense_finiteVectors (ρ : G →* (E →L[ℂ] E)) (hρ : ∀ v, Continuous fun g => ρ g v) :
    Dense {v : E | FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g => ρ g v))} := by
  intro v
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hreg : μ.Regular := Measure.regular_haarMeasure
  have htop : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨I, hI⟩ := exists_integralMap μ (hρ v)
  -- the map is equivariant
  have heq : ∀ h f, ρ h (I f) = I (translation μ h f) := fun h f => by
    have hint : Integrable (fun g => f g • ρ g v) μ := by
      obtain ⟨C, hC⟩ := (isCompact_range (hρ v)).isBounded.exists_norm_le
      exact ((Lp.memLp f).integrable one_le_two).smul_bdd C
        ((hρ v).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
        (ae_of_all _ fun g => hC _ ⟨g, rfl⟩)
    rw [hI, hI, ← (ρ h).integral_comp_comm hint]
    have h1 : ∫ g, translation μ h f g • ρ g v ∂μ = ∫ g, f (h⁻¹ * g) • ρ g v ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [translation_ae_eq μ h f] with g hg
      rw [hg]
    rw [h1, ← integral_mul_left_eq_self (fun g => f (h⁻¹ * g) • ρ g v) h]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [map_smul, inv_mul_cancel_left, map_mul, mul_apply_eq_comp]
  -- the image of an invariant subspace of finite dimension consists of vectors of finite type
  have hfin : ∀ V : KTheory.FiniteInvariant (translation μ), ∀ f ∈ V.1,
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g => ρ g (I f))) := fun V f hf =>
    Submodule.finiteDimensional_of_le (S₂ := V.1.map (I : Lp ℂ 2 μ →ₗ[ℂ] E))
      (Submodule.span_le.2 (by
        rintro _ ⟨g, rfl⟩
        exact ⟨translation μ g f, V.2.2 g f hf, (heq g f).symm⟩))
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- an average over a small neighbourhood of the unit is near the vector
  let U : Set G := {g | ρ g v ∈ Metric.ball v (ε / 2)}
  have hU : IsOpen U := Metric.isOpen_ball.preimage (hρ v)
  have h1 : (1 : G) ∈ U := by
    change ρ 1 v ∈ Metric.ball v (ε / 2)
    rw [map_one]
    exact Metric.mem_ball_self (half_pos hε)
  let f₀ : Lp ℂ 2 μ := indicatorConstLp 2 hU.measurableSet (measure_ne_top μ U) ((μ.real U)⁻¹ : ℂ)
  have hI₀ : I f₀ ∈ Metric.closedBall v (ε / 2) := by
    have h : I f₀ = ⨍ g in U, ρ g v ∂μ := by
      rw [hI, setAverage_eq, ← integral_indicator hU.measurableSet, ← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hU.measurableSet)
        (hμs := measure_ne_top μ U) (c := ((μ.real U)⁻¹ : ℂ))] with g hg
      rw [hg]
      by_cases hgU : g ∈ U
      · rw [Set.indicator_of_mem hgU, Set.indicator_of_mem hgU, ← Complex.ofReal_inv,
          Complex.coe_smul]
      · rw [Set.indicator_of_notMem hgU, Set.indicator_of_notMem hgU, zero_smul, smul_zero]
    rw [h]
    refine (convex_closedBall v (ε / 2)).set_average_mem Metric.isClosed_closedBall
      (hU.measure_pos μ ⟨1, h1⟩).ne' (measure_ne_top μ U) ?_ ?_
    · exact (ae_restrict_iff' hU.measurableSet).2
        (ae_of_all _ fun g hg => Metric.ball_subset_closedBall hg)
    · exact ((hρ v).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
  -- the function is a limit of functions in invariant subspaces of finite dimension
  have hd : f₀ ∈ closure ((⨆ V : KTheory.FiniteInvariant (translation μ), V.1 :
      Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, KTheory.topologicalClosure_iSup_finiteInvariant]
    · trivial
    · exact fun f => (continuous_id.smul continuous_const).comp
        (DomMulAct.continuous_mk.comp continuous_inv)
    · exact fun g f => norm_smul_Lp (DomMulAct.mk g⁻¹) f
  obtain ⟨_, ⟨f, hf, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1
    (image_closure_subset_closure_image I.continuous ⟨f₀, hd, rfl⟩) _ (half_pos hε)
  obtain ⟨V, hV⟩ := (Submodule.mem_iSup_of_directed _
    fun a b => KTheory.FiniteInvariant.directed a b).1 hf
  refine ⟨I f, hfin V f hV, ?_⟩
  calc dist v (I f) ≤ dist v (I f₀) + dist (I f₀) (I f) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (by rw [dist_comm]; exact hI₀) hdist
    _ = ε := add_halves ε

end FurtherNotions.CrossedProduct
