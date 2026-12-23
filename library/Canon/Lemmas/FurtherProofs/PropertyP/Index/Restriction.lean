/-
The spectral flow of the restriction of an operator to a reducing subspace.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ReducedFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointPair

/-!
# Restrictions to reducing subspaces

An operator with compact resolvent restricts to a closed subspace which reduces it.  The flow of the
restriction is that of the operator with the term cut down to the subspace.

## Main results

* `FurtherProofs.PropertyP.IsReducing.compactResolvent`: the restriction has compact resolvent.
* `FurtherProofs.PropertyP.IsReducing.boundedFlow_eq`: its flow.
-/

open Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow SpectralFlow.CompactResolvent FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  {j T : X →L[ℝ] 𝓗} {S : Submodule ℝ 𝓗} [CompleteSpace S] {𝒥 : Submodule ℝ X}
  {j₁ T₁ : ↥𝒥 →L[ℝ] ↥S} {K : 𝓗 →L[ℝ] 𝓗} {K₁ : ↥S →L[ℝ] ↥S}

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The projection onto a reducing subspace. -/
theorem IsReducing.reduces (h : IsReducing j T S S) : Reduces j T S.starProjection where
  idem v := by
    rw [Submodule.starProjection_eq_self_iff]
    exact S.starProjection_apply_mem v
  symm v w := S.inner_starProjection_left_eq_right v w
  map a := by
    obtain ⟨b, h1, h2, h3, h4⟩ := h a
    exact ⟨b, (Submodule.eq_starProjection_of_mem_orthogonal h1 h2).symm,
      (Submodule.eq_starProjection_of_mem_orthogonal h3 h4).symm⟩

/-- The flow between two perturbations which an isometry carries to each other is that of the
isometry. -/
theorem boundedFlow_eq_of_intertwines (hT : CompactResolvent j T) {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗}
    {W K' : 𝓗 →L[ℝ] 𝓗} (hU : Intertwines j T j T U W) (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗)
    (hi : Intertwines j (perturbed j T K) j (perturbed j T K') U 0) :
    boundedFlow j T K' K = boundedFlow j T 0 W := by
  have hW := hU.mem_symmOps hT hT
  have h1 := Intertwines.unique hT (compactResolvent_perturbed hT hK') (fun _ => rfl)
    (hU.add K') ((Intertwines.refl_perturbed j T K).trans hi)
  have hz : ∀ V : 𝓗 ≃ₗᵢ[ℝ] 𝓗, conjOp V (0 : 𝓗 →L[ℝ] 𝓗) = 0 := fun V => by
    ext v : 1
    simp
  have h2 := hU.boundedFlow_map hT hT zero_mem_symmOps hK'
  rw [h1, hz, hz, add_zero, add_zero] at h2
  have h3 := boundedFlow_add hT zero_mem_symmOps hW hK
  have h4 := boundedFlow_add hT zero_mem_symmOps hK' hK
  omega

section

variable (h : IsReducing j T S S) (hT : CompactResolvent j T) (h𝒥 : ∀ x, x ∈ 𝒥 ↔ j x ∈ S)
  (hj : ∀ x, (j₁ x : 𝓗) = j x) (hT₁ : ∀ x, (T₁ x : 𝓗) = T x)

include h hT h𝒥 hj hT₁

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- **The restriction to a reducing subspace has compact resolvent.** -/
theorem IsReducing.compactResolvent : CompactResolvent j₁ T₁ := by
  have hval : ∀ (c : ℝ) x, ((T₁ - c • j₁) x : 𝓗) = (T - c • j) x := fun c x => by
    simp [hj, hT₁]
  refine ⟨?_, fun a b hab => Subtype.ext (hT.injective ?_), fun a b => ?_, ?_⟩
  · have h1 : j₁ = (j ∘L 𝒥.subtypeL).codRestrict S fun x => (h𝒥 x).1 x.2 :=
      ContinuousLinearMap.ext fun x => Subtype.ext (hj x)
    rw [h1]
    exact (hT.isCompactOperator.comp_clm 𝒥.subtypeL).codRestrict _
      (completeSpace_coe_iff_isComplete.1 ‹CompleteSpace S›).isClosed
  · rw [← hj, ← hj, hab]
  · rw [Submodule.coe_inner, Submodule.coe_inner, hj, hj, hT₁, hT₁]
    exact hT.symm a b
  · obtain ⟨c, hc⟩ := hT.exists_bijective
    refine ⟨c, fun a b hab => Subtype.ext (hc.1 (by rw [← hval, ← hval, hab])), fun w => ?_⟩
    obtain ⟨x, hx⟩ := hc.2 w
    obtain ⟨b, h1, h2⟩ := h.reduces.map x
    have h3 : (T - c • j) b = w := by
      have := congrArg S.starProjection hx
      rw [Submodule.starProjection_eq_self_iff.2 w.2] at this
      simpa [h1, h2] using this
    obtain rfl : b = x := hc.1 (h3.trans hx.symm)
    exact ⟨⟨b, (h𝒥 b).2 (Submodule.starProjection_eq_self_iff.1 h1.symm)⟩,
      Subtype.ext ((hval c _).trans h3)⟩

/-- **The flow of the restriction** is that of the term cut down to the subspace. -/
theorem IsReducing.boundedFlow_eq (hK : K ∈ symmOps 𝓗)
    (hPK : ∀ v, S.starProjection (K v) = K (S.starProjection v)) (hK₁ : ∀ v, (K₁ v : 𝓗) = K v) :
    boundedFlow j₁ T₁ 0 K₁ = boundedFlow j T 0 (S.starProjection ∘L K) := by
  have h𝒥c : IsClosed (𝒥 : Set X) := by
    rw [show (𝒥 : Set X) = j ⁻¹' S from Set.ext h𝒥]
    exact (completeSpace_coe_iff_isComplete.1 ‹CompleteSpace S›).isClosed.preimage j.continuous
  have : CompleteSpace 𝒥 := h𝒥c.completeSpace_coe
  have hT' := h.compactResolvent hT h𝒥 hj hT₁
  obtain ⟨Q, hQ1, hQ2⟩ := h.reduces.exists_lift hT
  have hQ : ∀ a, Q a ∈ 𝒥 := fun a => by
    rw [h𝒥, hQ1]
    exact S.starProjection_apply_mem _
  have hPK' : S.starProjection ∘L K ∈ symmOps 𝓗 := fun v w => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.reduces.symm, hK, hPK]
  have hK₁' : K₁ ∈ symmOps S := fun v w => by
    rw [Submodule.coe_inner, Submodule.coe_inner, hK₁, hK₁]
    exact hK v w
  have e1 : boundedFlow j₁ T₁ 0 K₁ = segmentFlow j₁ (fun t : ℝ => perturbed j₁ T₁ (t • K₁)) 0 1 :=
    segmentFlow_congr j₁ fun t => by simp [lineMap_apply_module']
  have e2 : boundedFlow j T 0 (S.starProjection ∘L K) =
      segmentFlow j (fun t : ℝ => perturbed j T (t • (S.starProjection ∘L K))) 0 1 :=
    segmentFlow_congr j fun t => by simp [lineMap_apply_module']
  rw [e1, e2]
  have hadj : ∀ v : 𝓗, (adjoint S.subtypeₗᵢ.toContinuousLinearMap v : 𝓗) = S.starProjection v :=
    fun v => by
      have h1 : adjoint S.subtypeₗᵢ.toContinuousLinearMap = S.orthogonalProjectionOnto :=
        S.adjoint_subtypeL
      rw [h1]
      rfl
  refine (segmentFlow_eq_of_blockDiagonal S.subtypeₗᵢ 𝒥.subtypeL (Q.codRestrict 𝒥 hQ)
    (fun x => (hj x).symm) (fun a => Subtype.ext ?_) convex_univ
    (fun t _ => compactResolvent_perturbed hT (smul_mem_symmOps hPK' t))
    ((continuous_perturbed j₁ T₁).comp (by fun_prop)).continuousOn
    (fun t _ => compactResolvent_perturbed hT' (smul_mem_symmOps hK₁' t)) T (fun t _ a => ?_)
    (fun b hb => Subtype.ext ?_) (mem_univ 0) (mem_univ 1)).symm
  · rw [hadj, hj]
    exact (hQ1 a).symm
  · show T a + t • S.starProjection (K (j a)) =
      (T₁ ⟨Q a, hQ a⟩ + t • K₁ (j₁ ⟨Q a, hQ a⟩) : 𝓗) + T (a - Q a)
    rw [hT₁, hK₁, hj, hQ1, hPK, map_sub]
    abel
  · rw [hadj, ← hQ2, show Q b = 0 from congrArg Subtype.val hb, map_zero]
    rfl

/-- **The restriction of an isometry** which preserves the subspace, with its term and its flow. -/
theorem IsReducing.exists_intertwines {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (hU : Intertwines j T j T U K)
    (hS : ∀ v, U v ∈ S ↔ v ∈ S) : ∃ (U₁ : ↥S ≃ₗᵢ[ℝ] ↥S) (L : ↥S →L[ℝ] ↥S),
      (∀ v, (U₁ v : 𝓗) = U v) ∧ Intertwines j₁ T₁ j₁ T₁ U₁ L ∧
        boundedFlow j₁ T₁ 0 L = boundedFlow j T 0 (S.starProjection ∘L K) := by
  have hS' : ∀ v, U.symm v ∈ S ↔ v ∈ S := fun v => by rw [← hS, U.apply_symm_apply]
  have hPU : ∀ v, S.starProjection (U v) = U (S.starProjection v) := fun v =>
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((hS _).2 (S.starProjection_apply_mem v)) fun w hw => by
        rw [← map_sub, ← U.apply_symm_apply w, U.inner_map_map]
        exact (Submodule.mem_orthogonal' _ _).1 (S.sub_starProjection_mem_orthogonal v) _
          ((hS' w).2 hw)
  have hPK := h.reduces.apply_comm h.reduces hT hU hPU
  have hK : ∀ v : ↥S, K v ∈ S := fun v => by
    rw [← Submodule.starProjection_eq_self_iff, hPK, Submodule.starProjection_eq_self_iff.2 v.2]
  let U₁ : ↥S ≃ₗᵢ[ℝ] ↥S :=
    { toFun := fun v => ⟨U v, (hS v).2 v.2⟩
      invFun := fun v => ⟨U.symm v, (hS' v).2 v.2⟩
      map_add' := fun v w => Subtype.ext (map_add U _ _)
      map_smul' := fun c v => Subtype.ext (map_smul U _ _)
      left_inv := fun v => Subtype.ext (U.symm_apply_apply _)
      right_inv := fun v => Subtype.ext (U.apply_symm_apply _)
      norm_map' := fun v => U.norm_map v }
  refine ⟨U₁, (K ∘L S.subtypeL).codRestrict S hK, fun v => rfl, ⟨fun a => ?_, fun a => ?_⟩,
    h.boundedFlow_eq hT h𝒥 hj hT₁ (hU.mem_symmOps hT hT) hPK fun v => rfl⟩
  · obtain ⟨a', h1, h2⟩ := hU.map a
    have h3 : a' ∈ 𝒥 := by
      rw [h𝒥, h1, hS, ← h𝒥]
      exact a.2
    exact ⟨⟨a', h3⟩, Subtype.ext ((hj _).trans (h1.trans (congrArg U (hj a).symm))),
      Subtype.ext ((hT₁ _).trans (h2.trans (congrArg U
        (congrArg₂ (· + ·) (hT₁ a).symm (congrArg K (hj a).symm)))))⟩
  · obtain ⟨a', h1⟩ := hU.inv a
    have h3 : a' ∈ 𝒥 := by
      rw [h𝒥, ← hS, ← h1, ← h𝒥]
      exact a.2
    exact ⟨⟨a', h3⟩, Subtype.ext ((hj a).trans (h1.trans (congrArg U (hj ⟨a', h3⟩).symm)))⟩

end

end FurtherProofs.PropertyP
