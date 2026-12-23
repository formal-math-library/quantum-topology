/-
Connections with small energy are bounded in L⁴ near a point of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.FourthPower
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The fourth power of the curvature over orbifolds

Near a point of a four-dimensional orbifold let the energy of a connection be small, and let its
self-dual curvature be bounded up to a small multiple of the curvature.  Then the curvature is
bounded in `L⁴` near the point, since this is true on the manifold over the orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_eLpNorm_energyDensity_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4}

/-- **Small curvature is bounded in `L⁴`** near a point. -/
theorem exists_eLpNorm_energyDensity_le [I.Boundaryless] [T2Space X] (F : QuaternionBundle T)
    (x : X) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (Λ : ℝ) {N : Set X}, N ∈ 𝓝 x → ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0, ∀ A : X → FormSpace,
      F.IsConnection A →
      ∫⁻ y in N, ENNReal.ofReal (F.energyDensity A y) ∂T.volume ≤ ENNReal.ofReal ε₀ →
      (∀ y ∈ N, ∀ i, ‖F.selfDualCurvature A i y‖ ≤ Λ + ε₀ * √(F.energyDensity A y)) →
      eLpNorm (fun y => √(F.energyDensity A y)) 4 (T.volume.restrict V) ≤ K := by
  set y : Cover I X := lift x
  have hyx : proj y = x := proj_lift x
  by_contra hG
  obtain ⟨W₀, s₀, hyW₀, -, hW₀⟩ := exists_isUniformized_subset (y := y) Filter.univ_mem
  have hcard {W : Set (Cover I X)} {s : Finset (Move I X)} (hW : IsUniformized W s) (hy : y ∈ W) :
      1 ≤ s.card := by
    obtain ⟨m, hm, -⟩ := hW.surjOn hy ⟨hy, rfl⟩
    exact Finset.card_pos.2 ⟨m, hm⟩
  have hs₀ : (1 : ℝ) ≤ s₀.card := by exact_mod_cast hcard hW₀ hyW₀
  obtain ⟨ε₁, hε₁, h⟩ := InstantonKnot.QuaternionBundle.exists_eLpNorm_energyDensity_le F.onCover y
  refine hG ⟨ε₁ / s₀.card, by positivity, fun Λ N hN => ?_⟩
  have hN' : W₀ ∩ proj ⁻¹' interior N ∈ 𝓝 y := (hW₀.inter_preimage isOpen_interior).isOpen.mem_nhds
    ⟨hyW₀, by rw [mem_preimage, hyx]; exact mem_interior_iff_mem_nhds.2 hN⟩
  by_contra hG
  obtain ⟨V, hV, K, hK⟩ := h Λ hN'
  obtain ⟨W, s, hyW, hWV, hW⟩ := exists_isUniformized_subset (y := y) hV
  refine hG ⟨proj '' W, hyx ▸ (isOpenMap_proj W hW.isOpen).mem_nhds (mem_image_of_mem proj hyW), K,
    fun A hA hE hΛ => ?_⟩
  have h1 := hK (A ∘ proj) (isConnection_comp_proj_iff.2 hA) ?_ fun z hz i => ?_
  · simp only [energyDensity_proj (hA.1.isDiffAt _)] at h1
    have hc : Continuous fun y => √(F.energyDensity A y) := (continuous_energyDensity hA).sqrt
    have h2 : T.volume.restrict (proj '' W) ≤ (T.cover.volume.restrict W).map proj := by
      rw [T.map_restrict_of_isUniformized hW]
      exact Measure.le_iff.2 fun B _ => le_mul_of_one_le_left zero_le
        (by exact_mod_cast hcard hW hyW)
    refine (eLpNorm_mono_measure _ h2).trans ?_
    rw [eLpNorm_map_measure hc.aestronglyMeasurable continuous_proj.aemeasurable]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hWV le_rfl)).trans h1
  · simp only [energyDensity_proj (hA.1.isDiffAt _)]
    rw [← lintegral_map (f := fun x => ENNReal.ofReal (F.energyDensity A x))
      (continuous_energyDensity hA).measurable.ennreal_ofReal continuous_proj.measurable,
      T.map_restrict_of_isUniformized (hW₀.inter_preimage isOpen_interior), lintegral_smul_measure]
    have h2 : proj '' (W₀ ∩ proj ⁻¹' interior N) ⊆ N := by
      rintro _ ⟨z, hz, rfl⟩
      exact interior_subset hz.2
    refine (mul_le_mul' le_rfl ((lintegral_mono_set h2).trans hE)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
    exact ENNReal.mul_div_cancel (by exact_mod_cast (zero_lt_one.trans_le hs₀).ne') (by simp)
  · rw [selfDualCurvature_proj (hA.1.isDiffAt _), energyDensity_proj (hA.1.isDiffAt _)]
    refine (hΛ _ (interior_subset hz.2) i).trans (add_le_add le_rfl ?_)
    gcongr
    exact div_le_self hε₁.le hs₀

end FurtherProofs.Orbifold.QuaternionBundle
