/-
Integrals over the loops of a layer in coordinates.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerTerm

/-!
# Integrals in the coordinates of a layer

Integrals over the translates of a part of a layer of loops are bounded by integrals over the
coordinates.

## Main results

* `FurtherProofs.PropertyP.IsLoopCoordinates.setLIntegral_image_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  {q : G → ℍ[ℝ]} {e : Fin 3 → (x : N) → TangentSpace I x} {c : F → N} {D K : Set F}
  {b : Fin 3 → F} {k : Fin 3} {r : ℝ}

/-- **Integrals over a translate** of a compact part of a layer. -/
theorem IsLoopCoordinates.setLIntegral_image_le (h : IsLoopCoordinates q e c D b k r)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ψ : (Fin 3 → ℝ) ≃L[ℝ] F)
    (hψ : ∀ i, ψ (Pi.single i 1) = b i) (hK : IsCompact K) (hKD : K ⊆ D) (g : G) (φ : N → ℝ≥0∞) :
    ∫⁻ y in (fun x => g • c x) '' K, φ y ∂frameVolume e ≤
      ∫⁻ x in K, φ (g • c x) ∂(volume.map ψ) := by
  have hg : ∀ y ∈ D, MDifferentiableAt 𝓘(ℝ, F) I (fun y => g • c y) y ∧
      ∀ i, mfderiv 𝓘(ℝ, F) I (fun y => g • c y) y (b i) = e i (g • c y) := fun y hy => by
    have h1 := (h.isLocalDiffeomorphAt y hy).mdifferentiableAt (by simp)
    have h2 := ((ht.contMDiff_smul g) (c y)).mdifferentiableAt (by simp)
    refine ⟨h2.comp y h1, fun i => ?_⟩
    refine (congrArg (fun T : F →L[ℝ] E => T (b i)) (mfderiv_comp y h2 h1)).trans ?_
    exact (congrArg (mfderiv I I (fun p : N => g • p) (c y)) (h.mfderiv_eq y i hy)).trans
      (ht.mfderiv_smul g i (c y))
  have hB : IsCompact (ψ ⁻¹' K) := ψ.toHomeomorph.isClosedEmbedding.isCompact_preimage hK
  -- finitely many pieces on which the coordinates are injective
  have hinj : ∀ x ∈ K, ∃ U ∈ 𝓝 x, IsOpen U ∧ InjOn c U := fun x hx => by
    obtain ⟨Φ, hx', hΦ⟩ := h.isLocalDiffeomorphAt x (hKD hx)
    exact ⟨Φ.source, Φ.open_source.mem_nhds hx', Φ.open_source,
      (Φ.toOpenPartialHomeomorph.injOn.congr hΦ.symm)⟩
  choose! U hU hUo hUi using hinj
  obtain ⟨t, ht', hKt⟩ := hK.elim_nhds_subcover U hU
  have h1 := frameVolume_restrict_image_le_map (Φ := fun y => g • c (ψ y)) (O := ψ ⁻¹' D)
    (A := fun _ => 1) (B := ψ ⁻¹' K) (P := fun x : t => ψ ⁻¹' U x) he
    (h.isOpen.preimage ψ.continuous) (fun y hy => (hg _ hy).1.comp y
      ψ.differentiableAt.mdifferentiableAt) (fun _ => by simp) (fun y hy i => by
        have h2 := mfderiv_comp y (hg _ hy).1 ψ.differentiableAt.mdifferentiableAt
        rw [mfderiv_eq_fderiv, ψ.fderiv] at h2
        have h3 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (fun y => g • c (ψ y)) y (Pi.single i (1 : ℝ)) =
            e i (g • c (ψ y)) := by
          refine (congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] E => T (Pi.single i 1)) h2).trans ?_
          exact (congrArg (mfderiv 𝓘(ℝ, F) I (fun y => g • c y) (ψ y)) (hψ i)).trans ((hg _ hy).2 i)
        rw [h3]
        simp [Matrix.one_apply]) hB.measurableSet (preimage_mono hKD)
      (fun x => ((hUo x (ht' x x.2)).preimage ψ.continuous).measurableSet)
      (fun y hy => by simpa using hKt hy) fun x y hy z hz hyz =>
        ψ.injective (hUi x (ht' x x.2) hy.2 hz.2 (MulAction.injective g hyz))
  have h2 : (fun y => g • c (ψ y)) '' (ψ ⁻¹' K) = (fun x => g • c x) '' K := by
    rw [← image_preimage_eq K ψ.surjective, image_image, preimage_image_eq _ ψ.injective]
  rw [h2] at h1
  refine (lintegral_mono' h1 le_rfl).trans ((lintegral_map_le _ _).trans_eq ?_)
  have h3 := Measure.restrict_map (μ := volume) ψ.continuous.measurable hK.measurableSet
  rw [h3]
  exact (lintegral_map_equiv (fun x => φ (g • c x)) ψ.toHomeomorph.toMeasurableEquiv).symm

variable [Finite G] [CompactSpace N] {W : F → ℝ}

/-- **Integrals with the weight** of a layer. -/
theorem IsLoopCoordinates.exists_lintegral_weight_le (h : IsLoopCoordinates q e c D b k r)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hW : IsLoopWeight G c D (b k) K W)
    (ψ : (Fin 3 → ℝ) ≃L[ℝ] F) (hψ : ∀ i, ψ (Pi.single i 1) = b i) :
    ∃ C : ℝ≥0, ∀ φ : N → ℝ≥0∞, (∀ g : G, ∀ x ∈ K, φ (g • c x) = φ (c x)) →
      ∫⁻ y, ‖(h.loopLayer he ht hW).weight y‖ₑ * φ y ∂frameVolume e ≤
        C * ∫⁻ x in K, φ (c x) ∂(volume.map ψ) := by
  have := Fintype.ofFinite G
  obtain ⟨B, hB⟩ := (h.loopLayer he ht hW).exists_enorm_weight_le
  refine ⟨Fintype.card G * B, fun φ hφ => ?_⟩
  set T : G → Set N := fun g => (fun x => g • c x) '' K
  have hc : ∀ g : G, ContinuousOn (fun x => g • c x) K := fun g x hx =>
    ((ht.contMDiff_smul g).continuous.continuousAt.comp
      (h.isLocalDiffeomorphAt x (hW.subset hx)).contMDiffAt.continuousAt).continuousWithinAt
  have hT : ∀ g, MeasurableSet (T g) := fun g =>
    (hW.isCompact.image_of_continuousOn (hc g)).measurableSet
  have h0 : (⋃ g, T g).indicator (fun y => ‖(h.loopLayer he ht hW).weight y‖ₑ * φ y) =
      fun y => ‖(h.loopLayer he ht hW).weight y‖ₑ * φ y := by
    refine indicator_eq_self.2 fun y hy => ?_
    have hy0 : (h.loopLayer he ht hW).weight y ≠ 0 := fun h1 => hy (by simp [h1])
    by_cases hy' : y ∈ IsLoopCoordinates.region G c D
    · obtain ⟨g, x, hx, rfl⟩ := hy'
      rw [h.loopLayer_weight he ht hW g hx] at hy0
      obtain ⟨g', x', hx', h1⟩ := hW.exists_of_ne_zero x hx hy0
      exact mem_iUnion.2 ⟨g * g', x', hx', (mul_smul g g' (c x')).trans (by rw [h1])⟩
    · exact absurd (coordinateWeight_eq_zero hy') hy0
  rw [← h0, lintegral_indicator (MeasurableSet.iUnion hT)]
  refine (lintegral_iUnion_le T _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun g _ => (setLIntegral_mono' (hT g) fun y _ =>
    mul_le_mul_left (hB y) (φ y)).trans ((lintegral_const_mul' _ _ ENNReal.coe_ne_top).trans_le
      (mul_le_mul_right ((h.setLIntegral_image_le he ht ψ hψ hW.isCompact hW.subset g φ).trans_eq
        (setLIntegral_congr_fun hW.isCompact.measurableSet (hφ g))) _))).trans_eq ?_
  simp [mul_assoc]

end FurtherProofs.PropertyP
