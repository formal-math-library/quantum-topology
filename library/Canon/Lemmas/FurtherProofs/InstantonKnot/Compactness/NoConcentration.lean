/-
Connections of a bundle with small energy near a point have no concentration of energy there.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.NoConcentration

/-!
# Small energy does not concentrate

Connections of a bundle whose energy near a point is below a fixed constant and whose self-dual
curvature is bounded there, up to a small multiple of the curvature, have arbitrarily small energy
on small neighbourhoods of the point, uniformly.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_forall_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}

/-- **Small energy does not concentrate** where the self-dual curvature is bounded, up to a small
multiple of the curvature. -/
theorem exists_forall_energy_le (F : QuaternionBundle T) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {ι : Type*} {l : Filter ι} {A : ι → M → FormSpace} {x : M}, (∀ n, F.IsConnection (A n)) →
      (∃ V ∈ 𝓝 x, ∀ᶠ n in l,
        ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε₀) →
      (∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
        ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ε₀ * √(F.energyDensity (A n) y)) →
      ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
        ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε := by
  obtain ⟨ε₀, hε₀, h⟩ := PropertyP.exists_forall_energy_le I
  refine ⟨ε₀ / 2, half_pos hε₀, ?_⟩
  rintro ι l A x hA ⟨V₁, hV₁, hE⟩ ⟨Λ, V₂, hV₂, hΛ⟩ ε hε
  set k := T.index x
  set x' : T.piece k := ⟨x, T.mem_source_index x⟩
  have ho : Topology.IsOpenEmbedding (Subtype.val : T.piece k → M) := (T.piece k).isOpenEmbedding'
  have h1 : ∀ᶠ n in l, ∫⁻ y in Subtype.val ⁻¹' interior V₁, ENNReal.ofReal (PropertyP.energyDensity
      (T.isLocalFrameOn_gaugeFrame k) (F.localForm k (A n)) y) ∂frameVolume (T.gaugeFrame k) ≤
        ENNReal.ofReal ε₀ := by
    filter_upwards [hE] with n hn
    rw [setLIntegral_energyDensity_localForm (hA n) k isOpen_interior.measurableSet]
    refine (lintegral_mono_set (inter_subset_left.trans interior_subset)).trans (hn.trans ?_)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ∀ᶠ n in l, ∀ y ∈ (Subtype.val ⁻¹' V₂ : Set (T.piece k)), ∀ i,
      ‖PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k (A n)) i y‖ ≤
        2 * Λ + ε₀ * √(PropertyP.energyDensity (T.isLocalFrameOn_gaugeFrame k)
          (F.localForm k (A n)) y) := by
    filter_upwards [hΛ] with n hn y hy i
    rw [energyDensity_localForm ((hA n).1.isDiffAt _)]
    have h3 (i) := hn y hy i
    set r := Λ + ε₀ / 2 * √(F.energyDensity (A n) y)
    have hr : 0 ≤ r := (norm_nonneg _).trans (h3 0)
    refine ((pow_le_pow_iff_left₀ (b := 2 * r) (norm_nonneg _) (by positivity) two_ne_zero).1
      ?_).trans_eq (by ring)
    refine (Finset.single_le_sum (f := fun i => ‖PropertyP.selfDualCurvature
      (T.isLocalFrameOn_gaugeFrame k) (F.localForm k (A n)) i y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans ?_
    rw [sum_norm_selfDualCurvature_localForm_sq (hA n), Fin.sum_univ_three]
    have h4 (i) := pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2
    nlinarith [h4 0, h4 1, h4 2]
  obtain ⟨V, hV, hVn⟩ := h (T.isLocalFrameOn_gaugeFrame k) (x := x')
    (fun n => isConnection_iff.1 (hA n) k)
    ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hV₁), h1⟩
    ⟨_, _, continuous_subtype_val.continuousAt.preimage_mem_nhds hV₂, h2⟩ ε hε
  refine ⟨Subtype.val '' interior V, ho.image_mem_nhds.2 (interior_mem_nhds.2 hV), ?_⟩
  filter_upwards [hVn] with n hn
  have h3 := setLIntegral_energyDensity_localForm (hA n) k
    (ho.isOpenMap _ isOpen_interior : IsOpen (Subtype.val '' interior V)).measurableSet
  rw [preimage_image_eq _ Subtype.val_injective,
    inter_eq_left.2 (image_subset_iff.2 fun y _ => y.2)] at h3
  rw [← h3]
  exact (lintegral_mono_set interior_subset).trans hn

end FurtherProofs.InstantonKnot.QuaternionBundle
