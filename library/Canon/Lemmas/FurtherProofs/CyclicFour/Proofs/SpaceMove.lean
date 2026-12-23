/-
The flat Whitney move in a four-dimensional space.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.HandleCalculus.StandardBalls
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.WhitneyMove
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.SpinNear

/-!
# The flat Whitney move in a four-dimensional space

A four-dimensional space embeds into the four-sphere and is spin, so the flat Whitney move over a
cyclic group applies to its open subsets.

## Main results

* `FurtherProofs.CyclicFour.exists_homeomorph_flatWhitneyMove_of_finrank`: the move.
-/

open Set Function Filter Topology Metric Module Manifold
open Canon HandleCalculus.Wall SimplyConnectedFour
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

/-- A homeomorphism fixed off the image of an open embedding, seen from its source. -/
private theorem exists_homeomorph_conj {V X : Type*} [TopologicalSpace V] [TopologicalSpace X]
    {F : V → X} (hF : IsEmbedding F) (φ : X ≃ₜ X) (h : ∀ x ∉ range F, φ x = x) :
    ∃ ψ : V ≃ₜ V, ∀ v, F (ψ v) = φ (F v) := by
  have hiff : ∀ x, x ∈ range F ↔ φ x ∈ range F := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_contra hφ
      exact hφ ((φ.injective (h _ hφ)).symm ▸ hx)
    · by_contra hφ
      exact hφ (h x hφ ▸ hx)
  refine ⟨(hF.toHomeomorph.trans (φ.subtype hiff)).trans hF.toHomeomorph.symm, fun v => ?_⟩
  exact congrArg Subtype.val (hF.toHomeomorph.apply_symm_apply _)

/-- **The flat Whitney move in a four-dimensional space.** -/
theorem exists_homeomorph_flatWhitneyMove_of_finrank {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hV : finrank ℝ V = 4) {S O A B : Set V} (hO : IsOpen O) (hS : IsOpen S)
    (hpc : IsPathConnected S) (hSO : S = O \ (A ∪ B))
    (hcyc : ∀ x : ↥S, IsCyclic (FundamentalGroup ↥S x)) {Θ : ℂ × ℂ → V} {N : Set (ℂ × ℂ)}
    (hN : IsOpen N) (hedge : whitneyEdge ×ˢ ({0} : Set ℂ) ⊆ N)
    (hΘ : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, V) ∞ Θ z) (hinj : InjOn Θ N)
    (hNO : MapsTo Θ N O) (hA : ∀ z ∈ N, (Θ z ∈ A ↔ z ∈ sheet))
    (hB : ∀ z ∈ N, (Θ z ∈ B ↔ z ∈ sheet'))
    (hnull : ∀ c : C(Circle, ↥S), (∀ θ, (c θ : V) ∈ Θ '' N) → c.Nullhomotopic) :
    ∃ (φ : V ≃ₜ V) (C : Set V), IsCompact C ∧ C ⊆ O ∧ (∀ x ∉ C, φ x = x) ∧
      A ∩ φ '' B = (A ∩ B) \ {Θ (-1, 0), Θ (1, 0)} := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  -- the space in the four-sphere
  let Z : ClosedFour := BordismB.sphere 3
  obtain ⟨F₀, hF₀, hF₀i, -⟩ := HandleCalculus.exists_positiveChart Z
    (Classical.arbitrary (BordismB.sphere 3).carrier)
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := ContinuousLinearEquiv.ofFinrankEq (by simp [hV])
  let F : V → Z.carrier := fun q => F₀ (L q)
  have hF : IsLocalDiffeomorph 𝓘(ℝ, V) (𝓡∂ 4) ∞ F := fun q =>
    IsLocalDiffeomorphAt.comp (g := F₀) (f := L) _ _ (L.toDiffeomorph.isLocalDiffeomorph q)
      (hF₀ (L q))
  have hFi : Injective F := hF₀i.comp L.injective
  have hFo : IsOpenEmbedding F :=
    .of_continuous_injective_isOpenMap hF.contMDiff.continuous hFi hF.isOpenMap
  -- its image is spin
  let M : (ℂ × ℂ) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hV, Complex.finrank_real_complex])
  have hFM : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (F ∘ M) := fun q =>
    IsLocalDiffeomorphAt.comp (g := F) (f := M) _ _ (M.toDiffeomorph.isLocalDiffeomorph q) (hF _)
  obtain ⟨u, hu⟩ := isSpinOn_range_planes hFM (hFi.comp M.injective)
  have hOF : F '' O ⊆ range (F ∘ M) := by
    rw [M.surjective.range_comp]
    exact image_subset_range F O
  -- the open set in the image
  let h : ↥S ≃ₜ ↥(F '' S) := hFo.isEmbedding.homeomorphImage S
  have := isPathConnected_iff_pathConnectedSpace.1 (hpc.image hFo.continuous)
  obtain ⟨φ, C, hC, hCO, hfix, hmeet⟩ := exists_homeomorph_flatWhitneyMove (A := F '' A)
    (B := F '' B) (hFo.isOpenMap O hO) (hFo.isOpenMap S hS)
    (by rw [← image_union, ← image_sdiff hFi, ← hSO]) (fun x => by
      obtain ⟨x, rfl⟩ := h.surjective x
      have := hcyc x
      exact isCyclic_of_surjective _ (FundamentalGroup.map_homeomorph_bijective h x).2)
    (hu.restrictHom hOF) (Θ := F ∘ Θ) hN hedge
    (fun z hz => IsLocalDiffeomorphAt.comp _ _ (hΘ z hz) (hF _)) (hFi.comp_injOn hinj)
    (fun z hz => mem_image_of_mem F (hNO hz)) (fun z hz => (hFi.mem_set_image).trans (hA z hz))
    (fun z hz => (hFi.mem_set_image).trans (hB z hz)) (by
      rintro c ⟨c', hc'⟩
      have hc := (hnull ((h.symm : C(↥(F '' S), ↥S)).comp c) fun θ =>
        ⟨c' θ, (hc' θ).1, hFi ((hc' θ).2.symm.trans
          (congrArg Subtype.val (h.apply_symm_apply (c θ))).symm)⟩).comp_right
            (h : C(↥S, ↥(F '' S)))
      convert hc
      ext θ
      exact congrArg Subtype.val (h.apply_symm_apply (c θ)).symm)
  have hCF : C ⊆ range F := hCO.trans (image_subset_range F O)
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_conj hFo.isEmbedding φ fun x hx => hfix x fun h => hx (hCF h)
  refine ⟨ψ, F ⁻¹' C, hFo.isEmbedding.isInducing.isCompact_preimage' hC hCF,
    fun v hv => hFi.mem_set_image.1 (hCO hv), fun v hv => hFi ((hψ v).trans (hfix _ hv)),
    hFi.image_injective ?_⟩
  rw [image_inter hFi, image_sdiff hFi, image_inter hFi, image_pair, image_image, image_congr'
    fun v => hψ v, ← image_image φ F]
  exact hmeet

end FurtherProofs.CyclicFour
