/-
A manifold covered by two closed submanifolds of vector spaces is one itself.
-/
import Canon.Lemmas.Manifold.EmbeddingExtension

/-!
# Closed embeddings of manifolds with two parts

Let a manifold be covered by two open parts, each of which is a closed submanifold of a vector
space.  A function that cuts off the coordinates of each part near the complement of this part gives
an embedding of the whole manifold as a closed submanifold of a vector space.

## Main definitions and results

* `SymplecticKhovanov.IsProperPart U f`: by the map `f` the part `U` is a closed submanifold.
* `SymplecticKhovanov.IsProperPart.exists_isClosedEmbedding`: the embedding of the union.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- A vector that the derivative of a map kills is killed by that of its functions. -/
theorem mfderiv_comp_eq_zero {g : W → W'} {f : X → W} {x : X} (hg : DifferentiableAt ℝ g (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, W) f x) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) f x v = 0) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W') (g ∘ f) x v = 0 := by
  rw [mfderiv_comp x hg.mdifferentiableAt hf, mfderiv_eq_fderiv]
  exact (congrArg (fderiv ℝ g (f x)) hv).trans (map_zero _)

/-- The map `f` embeds the open part `U` of the manifold as a closed submanifold of `W`. -/
structure IsProperPart (U : Set X) (f : X → W) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ f U
  injOn : InjOn f U
  injective_mfderiv : ∀ x ∈ U, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) f x)
  isCompact_preimage : ∀ K, IsCompact K → IsCompact (U ∩ f ⁻¹' K)

namespace IsProperPart

variable {U U' : Set X} {f : X → W} {f' : X → W'} {χ : X → ℝ}

/-- A cut off map of a part is smooth. -/
theorem contMDiff_smul (h : IsProperPart (E := E) U f) (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    (h0 : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ fun x => χ x • f x := by
  intro x
  by_cases hx : x ∈ U
  · exact (hχ x).smul ((h.contMDiffOn x hx).contMDiffAt (h.isOpen.mem_nhds hx))
  · refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [h0 x hx] with y hy
    rw [hy, zero_smul]

/-- Where it is not cut off, the map is an immersion together with the function that cuts it off. -/
theorem eq_zero_of_mfderiv_smul (h : IsProperPart (E := E) U f) (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    {x : X} (hx : x ∈ U) (h0 : χ x ≠ 0) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) χ x v = 0)
    (hv' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (fun x => χ x • f x) x v = 0) : v = 0 := by
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (fun x => χ x • f x) x v =
      χ x • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) f x v : W) :=
    Manifold.mfderiv_smul_apply_of_eq_zero ((hχ x).mdifferentiableAt (by simp))
      (((h.contMDiffOn x hx).contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) hv
  exact (injective_iff_map_eq_zero _).1 (h.injective_mfderiv x hx) v
    ((smul_eq_zero.1 (h1.symm.trans hv')).resolve_left h0)

/-- **A manifold with two closed parts** is a closed submanifold of a vector space.  Near a given
closed subset of the first part the embedding is that of this part. -/
theorem exists_isClosedEmbedding [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    [SecondCountableTopology X] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (h : IsProperPart (E := E) U f) (h' : IsProperPart (E := E) U' f') (hU : U ∪ U' = univ)
    {A : Set X} (hA : IsClosed A) (hAU : A ⊆ U) :
    ∃ e : X → ℝ × W × W', ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × W × W') ∞ e ∧ Topology.IsClosedEmbedding e ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × W × W') e x)) ∧
        ∀ᶠ x in 𝓝ˢ A, e x = (1, f x, 0) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have hd : Disjoint Uᶜ (U'ᶜ ∪ A) := disjoint_left.2 fun x hx hx' => by
    rcases hx' with hx' | hx'
    · exact (hU.ge (mem_univ x)).elim hx hx'
    · exact hx (hAU hx')
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    h.isOpen.isClosed_compl (h'.isOpen.isClosed_compl.union hA) hd
  have h0' : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0 := fun x hx => h0.filter_mono (nhds_le_nhdsSet hx)
  have h1' : ∀ x ∉ U', ∀ᶠ y in 𝓝 x, 1 - χ y = 0 := fun x hx =>
    (h1.filter_mono (nhds_le_nhdsSet (mem_union_left A hx))).mono fun y hy => by rw [hy, sub_self]
  have hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ := χ.contMDiff
  have hχ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun x => 1 - χ x := contMDiff_const.sub hχ
  have hf := h.contMDiff_smul hχ h0'
  have hf' := h'.contMDiff_smul hχ' h1'
  have hmem : ∀ x, χ x ≠ 0 → x ∈ U := fun x hx => by_contra fun hU => hx (h0' x hU).self_of_nhds
  have hmem' : ∀ x, 1 - χ x ≠ 0 → x ∈ U' := fun x hx =>
    by_contra fun hU => hx (h1' x hU).self_of_nhds
  set e : X → ℝ × W × W' := fun x => (χ x, χ x • f x, (1 - χ x) • f' x) with he
  have hes : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × W × W') ∞ e := by
    have h2 := hf.prodMk_space hf'
    exact hχ.prodMk_space h2
  refine ⟨e, hes, ?_, fun x => (injective_iff_map_eq_zero _).2 fun v hv => ?_,
    (h1.filter_mono (nhdsSet_mono subset_union_right)).mono fun x hx => by simp [he, hx]⟩
  · refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hes.continuous
      (fun x y hxy => ?_) (isProperMap_iff_isCompact_preimage.2
        ⟨hes.continuous, fun K hK => ?_⟩).isClosedMap
    · simp only [he, Prod.mk.injEq] at hxy
      obtain ⟨h2, h3, h4⟩ := hxy
      by_cases hx : χ x = 0
      · have h5 : 1 - χ x ≠ 0 := by simp [hx]
        rw [← h2] at h4
        exact h'.injOn (hmem' x h5) (hmem' y (h2 ▸ h5)) (smul_right_injective W' h5 h4)
      · rw [← h2] at h3
        exact h.injOn (hmem x hx) (hmem y (h2 ▸ hx)) (smul_right_injective W hx h3)
    · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
      refine ((h.isCompact_preimage _ (isCompact_closedBall 0 (2 * R))).union
        (h'.isCompact_preimage _ (isCompact_closedBall 0 (2 * R)))).of_isClosed_subset
          (hK.isClosed.preimage hes.continuous) fun x hx => ?_
      have h2 : ‖χ x • f x‖ ≤ R := (((norm_fst_le _).trans (norm_snd_le (e x))).trans (hR _ hx))
      have h3 : ‖(1 - χ x) • f' x‖ ≤ R :=
        (((norm_snd_le _).trans (norm_snd_le (e x))).trans (hR _ hx))
      rw [norm_smul, Real.norm_eq_abs] at h2 h3
      rcases le_total (1 / 2) (χ x) with h4 | h4
      · refine Or.inl ⟨hmem x (by linarith), mem_closedBall_zero_iff.2 ?_⟩
        rw [abs_of_nonneg (by linarith)] at h2
        nlinarith [norm_nonneg (f x)]
      · refine Or.inr ⟨hmem' x (by linarith), mem_closedBall_zero_iff.2 ?_⟩
        rw [abs_of_nonneg (by linarith)] at h3
        nlinarith [norm_nonneg (f' x)]
  · have hx' := (hes x).mdifferentiableAt (by simp)
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) χ x v = 0 := mfderiv_comp_eq_zero differentiableAt_fst hx' hv
    by_cases hx : χ x = 0
    · have h5 : 1 - χ x ≠ 0 := by simp [hx]
      exact h'.eq_zero_of_mfderiv_smul hχ' (hmem' x h5) h5
        (mfderiv_comp_eq_zero (g := fun r => 1 - r) (by fun_prop) ((hχ x).mdifferentiableAt
          (by simp)) h2)
        (mfderiv_comp_eq_zero (differentiableAt_snd.comp _ differentiableAt_snd) hx' hv)
    · exact h.eq_zero_of_mfderiv_smul hχ (hmem x hx) hx h2
        (mfderiv_comp_eq_zero (differentiableAt_fst.comp _ differentiableAt_snd) hx' hv)

end IsProperPart

end SymplecticKhovanov
