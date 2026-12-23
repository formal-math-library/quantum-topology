/-
The target of the strips with poles as a closed submanifold of a vector space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CoverEmbedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Target

/-!
# The target is a closed submanifold

The target of the strips with poles is covered by a fibre of the slice and by the coordinates near
the poles, which are closed submanifolds of the slice.  So it is a closed submanifold of a vector
space.

## Main results

* `SymplecticKhovanov.IsPoleTarget.isProperPart_range_left`,
  `SymplecticKhovanov.IsPoleTarget.isProperPart_range_right`: the two parts.
* `SymplecticKhovanov.IsPoleTarget.exists_isClosedEmbedding`: the embedding.
-/

open Set Function EmbeddedKahler FurtherProofs.SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- An open part whose points have the coordinates of a closed submanifold. -/
theorem isProperPart_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M X W : Type*}
    [TopologicalSpace M] [TopologicalSpace X] [ChartedSpace E X] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {j : M → X} {f : M → W} (hj : Topology.IsOpenEmbedding j)
    (hf : Topology.IsClosedEmbedding f)
    (hs : ∀ x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ (extend j f 0) (j x))
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (extend j f 0) (j x))) :
    IsProperPart (E := E) (range j) (extend j f 0) where
  isOpen := hj.isOpen_range
  contMDiffOn := forall_mem_range.2 fun x => (hs x).contMDiffWithinAt
  injOn := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hj.injective.extend_apply, hj.injective.extend_apply] at hxy
    rw [hf.injective hxy]
  injective_mfderiv := forall_mem_range.2 hd
  isCompact_preimage K hK := by
    convert (hf.isCompact_preimage hK).image hj.continuous using 1
    ext x
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      rw [mem_preimage, hj.injective.extend_apply] at hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, by rwa [mem_preimage, hj.injective.extend_apply]⟩

namespace IsPoleTarget

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace N] [ChartedSpace (Fin (2 * n) → ℂ) N] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] {ι : M → Slice n}
  {κ : N → Slice n} {j : M → X} {i : N → X}

omit [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N] in
/-- The part of the target covered by the fibre. -/
theorem isProperPart_range_left (h : IsPoleTarget ι κ j i)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) :
    IsProperPart (E := Fin (2 * n) → ℂ) (range j) (extend j ι 0) := by
  have hj := h.isChartExtension
  have h1 : extend j ι 0 ∘ j = ι :=
    funext fun x => hj.isOpenEmbedding.injective.extend_apply ι 0 x
  have h2 : ∀ x, ContMDiffAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Slice n) ∞ (extend j ι 0) (j x) :=
    fun x => hj.contMDiffAt_of_comp (by rw [h1]; exact hι.1.contMDiff x)
  refine isProperPart_range hj.isOpenEmbedding ⟨hι.1.isEmbedding, hι.2.1⟩ h2 fun x => ?_
  rw [← hj.mfderiv_comp ((h2 x).mdifferentiableAt (by simp)), h1]
  exact (hι.1.isImmersion.isImmersionAt x).mfderiv_injective (by simp)

omit [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] in
/-- The part of the target covered by the coordinates near the poles. -/
theorem isProperPart_range_right (h : IsPoleTarget ι κ j i)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) :
    IsProperPart (E := Fin (2 * n) → ℂ) (range i) (extend i κ 0) := by
  have h3 : extend i κ 0 ∘ i = κ := funext fun z => h.injective.extend_apply κ 0 z
  have h4 : ∀ z, ContMDiffAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Slice n) ∞ (extend i κ 0) (i z) :=
    fun z => (h.isLocalDiffeomorph z).contMDiffAt_comp_iff.1 (by rw [h3]; exact hκ.1.contMDiff z)
  have hi : Topology.IsOpenEmbedding i := .of_continuous_injective_isOpenMap
    h.isLocalDiffeomorph.isLocalHomeomorph.continuous h.injective h.isLocalDiffeomorph.isOpenMap
  refine isProperPart_range hi ⟨hκ.1.isEmbedding, hκ.2.1⟩ h4 fun z =>
    (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h7 := mfderiv_comp z ((h4 z).mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorph z).mdifferentiableAt (by simp))
  rw [h3] at h7
  obtain ⟨v, rfl⟩ :=
    ((h.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).surjective v
  have h8 : mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Slice n) κ z v = 0 :=
    (congrArg (fun L => L v) h7).trans hv
  rw [(injective_iff_map_eq_zero _).1
    ((hκ.1.isImmersion.isImmersionAt z).mfderiv_injective (by simp)) v h8, map_zero]

/-- **The target is a closed submanifold** of a vector space.  Near a subset of the fibre that is
closed in the target the embedding is that of the fibre. -/
theorem exists_isClosedEmbedding [T2Space X] [SecondCountableTopology X]
    (h : IsPoleTarget ι κ j i) (hι : IsKahlerEmbedding (d := 2 * n) ι)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) {A : Set M} (hA : IsClosed (j '' A)) :
    ∃ e : X → ℝ × Slice n × Slice n,
      ContMDiff 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, ℝ × Slice n × Slice n) ∞ e ∧
        Topology.IsClosedEmbedding e ∧
          (∀ x, Injective (mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, ℝ × Slice n × Slice n) e x)) ∧
            ∀ x ∈ A, ∀ᶠ y in 𝓝 x, e (j y) = (1, ι y, 0) := by
  have : FiniteDimensional ℝ (Slice n) := FiniteDimensional.complexToReal (Slice n)
  have hj := h.isChartExtension.isOpenEmbedding
  obtain ⟨e, he, hec, hed, heA⟩ := (h.isProperPart_range_left hι).exists_isClosedEmbedding
    (h.isProperPart_range_right hκ) h.range_union_range hA (image_subset_range j A)
  refine ⟨e, he, hec, hed, fun x hx => ?_⟩
  filter_upwards [(hj.continuous.tendsto x).eventually
    (heA.filter_mono (nhds_le_nhdsSet (mem_image_of_mem j hx)))] with y hy
  rw [hy, hj.injective.extend_apply]

end IsPoleTarget

end SymplecticKhovanov
