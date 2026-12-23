/-
The spectral flow of a term which moves a part of the kernel across zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ReducedFlow

/-!
# The flow across a part of the kernel

Let the orthogonal projection `P` reduce the operator `T` with compact resolvent.  For a small
positive number `δ` the operators `T - δ` and `T - δ + 2 δ P` have no kernel, and between them the
kernel of `T` in the range of `P` passes zero upwards.  So the flow is its dimension, and a small
bounded symmetric term does not change that.

## Main results

* `FurtherProofs.PropertyP.Reduces.exists_boundedFlow_eq_finrank`: the flow.
-/

open Module Set AffineMap Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow SpectralFlow.CompactResolvent FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {P : 𝓗 →L[ℝ] 𝓗}

namespace Reduces

/-- The eigenvalues of `T - δ + s P` are those of `T - δ` and `T - δ + s`. -/
private theorem injective_sub_smul (h : Reduces j T P) {δ s ν : ℝ}
    (h1 : Function.Injective (T - (ν + δ) • j)) (h2 : Function.Injective (T - (ν + δ - s) • j)) :
    Function.Injective
      (perturbed j T (0 - δ • ContinuousLinearMap.id ℝ 𝓗 + s • P) - ν • j) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : T x = (ν + δ) • j x - s • P (j x) := by
    have h0 : T x + (-(δ • j x) + s • P (j x)) - ν • j x = 0 := by
      simpa [perturbed_apply] using hx
    rw [← sub_eq_zero, ← h0]
    module
  obtain ⟨b, hb1, hb2⟩ := h.map x
  have hb : b = 0 := (injective_iff_map_eq_zero _).1 h2 b (by
    rw [_root_.sub_apply, _root_.smul_apply, hb1, hb2, hx', map_sub, map_smul, map_smul, h.idem]
    module)
  rw [hb, map_zero] at hb1
  refine (injective_iff_map_eq_zero _).1 h1 x ?_
  rw [_root_.sub_apply, _root_.smul_apply, hx', ← hb1, smul_zero, sub_zero, sub_self]

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- **The flow across a part of the kernel** is its dimension, also with a small further term. -/
theorem exists_boundedFlow_eq_finrank (h : Reduces j T P) (hT : CompactResolvent j T) :
    ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ, ∃ ε > (0 : ℝ), ∀ K ∈ symmOps 𝓗, ‖K‖ ≤ ε →
      Function.Injective (perturbed j T (K - δ • ContinuousLinearMap.id ℝ 𝓗)) ∧
      Function.Injective (perturbed j T (K - δ • ContinuousLinearMap.id ℝ 𝓗 + (2 * δ) • P)) ∧
      boundedFlow j T (K - δ • ContinuousLinearMap.id ℝ 𝓗)
        (K - δ • ContinuousLinearMap.id ℝ 𝓗 + (2 * δ) • P) =
        finrank ℝ ↥(LinearMap.ker T.toLinearMap ⊓ LinearMap.ker (j - P ∘L j).toLinearMap) := by
  obtain ⟨μ, hμ, hμ0⟩ := (hT.eventually_forall_injective.and self_mem_nhdsWithin).exists
  replace hμ0 : 0 < μ := hμ0
  refine ⟨μ / 3, by positivity, fun δ hδ => ?_⟩
  have hδ0 := hδ.1
  have hδμ : 3 * δ ≤ μ := by linarith [hδ.2]
  set Z : 𝓗 →L[ℝ] 𝓗 := 0 - δ • ContinuousLinearMap.id ℝ 𝓗 with hZ
  have hmem : ∀ K ∈ symmOps 𝓗, ∀ s : ℝ, K - δ • ContinuousLinearMap.id ℝ 𝓗 + s • P ∈ symmOps 𝓗 :=
    fun K hK s => add_mem_symmOps (by
      rw [sub_eq_add_neg, ← neg_smul]
      exact add_mem_symmOps hK (smul_mem_symmOps (fun _ _ => rfl) _)) (smul_mem_symmOps h.symm s)
  -- the line without the small term
  have hline : ∀ t : ℝ, lineMap Z (Z + (2 * δ) • P) t = Z + (2 * δ * t) • P := fun t => by
    rw [lineMap_apply_module']
    module
  have hinj : ∀ s ν : ℝ, ν + δ ∈ Icc (-μ) μ → ν + δ ≠ 0 → ν + δ - s ∈ Icc (-μ) μ → ν + δ - s ≠ 0 →
      Function.Injective (perturbed j T (Z + s • P) - ν • j) := fun s ν h1 h2 h3 h4 =>
    h.injective_sub_smul (hμ _ h1 h2) (hμ _ h3 h4)
  have hgap : IsGapLevel (fun t => toPMap j (perturbed j T (lineMap Z (Z + (2 * δ) • P) t))) 0 1
      (2 * δ) := by
    refine isGapLevel (by positivity) ((continuous_perturbed j T).comp
      lineMap_continuous).continuousOn (fun t _ => ?_) fun t ht => ?_
    · rw [hline]
      exact compactResolvent_perturbed hT (hmem 0 zero_mem_symmOps _)
    · rw [hline]
      have h1 : 0 ≤ δ * t := mul_nonneg hδ0.le ht.1
      have h2 : δ * t ≤ δ := mul_le_of_le_one_right hδ0.le ht.2
      exact ⟨hinj _ _ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩
        (by linarith), hinj _ _ ⟨by linarith, by linarith⟩ (by linarith)
          ⟨by linarith, by linarith⟩ (by linarith)⟩
  have hcount0 : eigenCount (toPMap j (perturbed j T Z)) (Icc 0 (2 * δ)) = 0 := by
    have hbot : spectralSubspace (toPMap j (perturbed j T Z)) (Icc 0 (2 * δ)) = ⊥ :=
      iSup₂_eq_bot.2 fun ν hν => (eigenspace_toPMap_eq_bot_iff hT.injective).2 (by
        have h0 := hinj 0 ν ⟨by linarith [hν.1], by linarith [hν.2]⟩ (by linarith [hν.1])
          ⟨by linarith [hν.1], by linarith [hν.2]⟩ (by linarith [hν.1])
        rwa [zero_smul, add_zero] at h0)
    rw [eigenCount, hbot, finrank_bot]
  have hcount1 : eigenCount (toPMap j (perturbed j T (Z + (2 * δ) • P))) (Icc 0 (2 * δ)) =
      finrank ℝ ↥(LinearMap.ker T.toLinearMap ⊓ LinearMap.ker (j - P ∘L j).toLinearMap) := by
    unfold eigenCount
    rw [spectralSubspace_eq_of_subset _ (singleton_subset_iff.2
      (show δ ∈ Icc 0 (2 * δ) from ⟨hδ0.le, by linarith⟩)) fun ν hν hne =>
        (eigenspace_toPMap_eq_bot_iff hT.injective).2 (hinj _ ν
          ⟨by linarith [hν.1], by linarith [hν.2]⟩ (by linarith [hν.1])
          ⟨by linarith [hν.1], by linarith [hν.2]⟩ fun h0 => hne (by
            rw [mem_singleton_iff]
            linarith)),
      ← Icc_self δ, spectralSubspace_Icc_self, eigenspace_toPMap hT.injective]
    have hker : LinearMap.ker ((perturbed j T (Z + (2 * δ) • P) : X →ₗ[ℝ] 𝓗) -
        δ • (j : X →ₗ[ℝ] 𝓗)) =
          LinearMap.ker T.toLinearMap ⊓ LinearMap.ker (j - P ∘L j).toLinearMap := by
      ext x
      have h0 : perturbed j T (Z + (2 * δ) • P) x - δ • j x =
          T x - (2 * δ) • (j x - P (j x)) := by
        simp only [hZ, perturbed_apply, _root_.add_apply, _root_.sub_apply, _root_.zero_apply,
          _root_.smul_apply, ContinuousLinearMap.id_apply]
        module
      have h1 : T x - (2 * δ) • (j x - P (j x)) = 0 ↔ T x = 0 ∧ j x - P (j x) = 0 := by
        refine ⟨fun hx => ?_, fun hx => by rw [hx.1, hx.2, smul_zero, sub_zero]⟩
        obtain ⟨b, hb1, hb2⟩ := h.map x
        have hxb : x - b = 0 := (injective_iff_map_eq_zero _).1
          (hμ (2 * δ) ⟨by linarith, by linarith⟩ (by positivity)) (x - b) (by
            rw [_root_.sub_apply, _root_.smul_apply, map_sub, map_sub, hb1, hb2, sub_eq_zero.1 hx,
              map_smul, map_sub, h.idem, sub_self, smul_zero, sub_zero, sub_self])
        have hjx : j x - P (j x) = 0 := by rw [← hb1, sub_eq_zero.1 hxb, sub_self]
        exact ⟨by rwa [hjx, smul_zero, sub_zero] at hx, hjx⟩
      exact (Eq.congr_left h0).trans h1
    rw [hker]
    exact (Submodule.equivMapOfInjective _ hT.injective _).finrank_eq.symm
  have hflow : boundedFlow j T Z (Z + (2 * δ) • P) =
      finrank ℝ ↥(LinearMap.ker T.toLinearMap ⊓ LinearMap.ker (j - P ∘L j).toLinearMap) := by
    have h0 := segmentFlow_eq (hgap.isSpectralFlow zero_le_one)
    rwa [lineMap_apply_zero, lineMap_apply_one, hcount0, hcount1, Nat.cast_zero, sub_zero] at h0
  -- the small term
  have hev : ∀ s : ℝ, Function.Injective (perturbed j T (Z + s • P)) → ∀ᶠ K in 𝓝[symmOps 𝓗] 0,
      Function.Injective (perturbed j T (K - δ • ContinuousLinearMap.id ℝ 𝓗 + s • P)) ∧
        boundedFlow j T 0 (K - δ • ContinuousLinearMap.id ℝ 𝓗 + s • P) =
          boundedFlow j T 0 (Z + s • P) := fun s hs => by
    have hlim : Tendsto (fun K => K - δ • ContinuousLinearMap.id ℝ 𝓗 + s • P) (𝓝[symmOps 𝓗] 0)
        (𝓝[symmOps 𝓗] (Z + s • P)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun K hK => hmem K hK s⟩
      have h0 : Continuous fun K : 𝓗 →L[ℝ] 𝓗 => K - δ • ContinuousLinearMap.id ℝ 𝓗 + s • P := by
        fun_prop
      exact (h0.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := (compactResolvent_perturbed hT (hmem 0 zero_mem_symmOps s)).eventually_injective
      (c := 0) (((continuous_perturbed j T).tendsto _).comp (hlim.mono_right nhdsWithin_le_nhds))
      (by rwa [zero_smul, sub_zero])
    have h2 := hlim.eventually (eventually_segmentFlow_eq (S := perturbed j T) (C := symmOps 𝓗)
      convex_symmOps (continuous_perturbed j T).continuousOn
      (fun p hp => compactResolvent_perturbed hT hp) zero_mem_symmOps
      (hmem 0 zero_mem_symmOps s) hs)
    filter_upwards [h1, h2] with K hK1 hK2
    exact ⟨by simpa using hK1, hK2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hev 0 (by
    simpa using hinj 0 0 ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩
      (by linarith))).and (hev (2 * δ) (by
    simpa using hinj (2 * δ) 0 ⟨by linarith, by linarith⟩ (by linarith)
      ⟨by linarith, by linarith⟩ (by linarith))))
  refine ⟨ε / 2, half_pos hε, fun K hK hKε => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hball ⟨mem_ball_zero_iff.2 (by linarith), hK⟩
  rw [zero_smul, add_zero] at h1
  rw [zero_smul, add_zero, add_zero] at h2
  refine ⟨h1, h3, ?_⟩
  have h5 := boundedFlow_add hT zero_mem_symmOps (hmem K hK 0) (hmem K hK (2 * δ))
  have h6 := boundedFlow_add hT zero_mem_symmOps (hmem 0 zero_mem_symmOps 0)
    (hmem 0 zero_mem_symmOps (2 * δ))
  rw [zero_smul, add_zero] at h5 h6
  rw [← hZ] at h6
  omega

end Reduces

end FurtherProofs.PropertyP
