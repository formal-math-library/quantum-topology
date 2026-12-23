/-
The parity of the spectral flow on a reducing subspace with a symmetry of order four.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.InvolutionFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ScalarTerm

/-!
# Even flows on reducing subspaces

Let the orthogonal projection `P` reduce an operator `T` with compact resolvent, and let `K` and
`K'` be terms which commute with `P`.  The flow from `P K` to `P K'` depends only on the range of
`P`.  If the square of a symmetry of order four is minus the identity there and the symmetry
commutes with `T + K` and `T + K'`, then it is even.

## Main results

* `FurtherProofs.PropertyP.Reduces.boundedFlow_comp_comp`: the flow depends on the range.
* `FurtherProofs.PropertyP.Reduces.even_boundedFlow`: the flow is even.
* `FurtherProofs.PropertyP.Reduces.even_boundedFlow_of_conj`: the flow from the transform of an
  operator by an isometry.
* `FurtherProofs.PropertyP.boundedFlow_sub_eq_sum`: the flow on a direct sum.
-/

open Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow SpectralFlow.CompactResolvent FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  {j T : X →L[ℝ] 𝓗} {P K K' : 𝓗 →L[ℝ] 𝓗}

omit [CompleteSpace 𝓗] in
theorem map_smul_id (P : 𝓗 →L[ℝ] 𝓗) (δ : ℝ) (v : 𝓗) :
    P ((δ • ContinuousLinearMap.id ℝ 𝓗) v) = (δ • ContinuousLinearMap.id ℝ 𝓗) (P v) :=
  map_smul P δ v

omit [CompleteSpace 𝓗] in
theorem map_add_smul_id (hPK : ∀ v, P (K v) = K (P v)) (δ : ℝ) (v : 𝓗) :
    P ((K + δ • ContinuousLinearMap.id ℝ 𝓗) v) = (K + δ • ContinuousLinearMap.id ℝ 𝓗) (P v) := by
  rw [_root_.add_apply, _root_.add_apply, map_add, hPK, map_smul_id]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The part of a symmetric term is symmetric. -/
theorem Reduces.comp_mem_symmOps (h : Reduces j T P) (hK : K ∈ symmOps 𝓗)
    (hPK : ∀ v, P (K v) = K (P v)) : P ∘L K ∈ symmOps 𝓗 := fun v w => by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.symm, hK, hPK]

/-- **The flow on the range of a projection** does not depend on the terms on the complement. -/
theorem Reduces.boundedFlow_comp_comp (h : Reduces j T P) (hT : CompactResolvent j T)
    (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗) (hPK : ∀ v, P (K v) = K (P v))
    (hPK' : ∀ v, P (K' v) = K' (P v)) :
    boundedFlow j T (P ∘L K) (P ∘L K') = boundedFlow j T (K' + P ∘L (K - K')) K' := by
  have hM : K' + P ∘L (K - K') ∈ symmOps 𝓗 := by
    refine add_mem_symmOps hK' (h.comp_mem_symmOps (fun v w => ?_) fun v => ?_)
    · rw [_root_.sub_apply, _root_.sub_apply, inner_sub_left, inner_sub_right, hK, hK']
    · rw [_root_.sub_apply, _root_.sub_apply, map_sub, hPK, hPK']
  have hPM : P ∘L (K' + P ∘L (K - K')) = P ∘L K := ContinuousLinearMap.ext fun v => by
    simp [h.idem]
  have h1 := h.boundedFlow_eq_add hT hM fun v => by
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_add, map_sub,
      hPK, hPK', h.idem]
  have h2 := h.boundedFlow_eq_add hT hK' hPK'
  have h3 : K' + P ∘L (K - K') - P ∘L K = K' - P ∘L K' := ContinuousLinearMap.ext fun v => by
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub]
    abel
  rw [hPM, h3] at h1
  have h4 := boundedFlow_add hT zero_mem_symmOps (h.comp_mem_symmOps hK hPK)
    (h.comp_mem_symmOps hK' hPK')
  have h5 := boundedFlow_add hT zero_mem_symmOps hM hK'
  omega

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The operators between `T + K' + P (K - K')` and `T + K'`. -/
private theorem perturbed_lineMap (t : ℝ) (a : X) :
    perturbed j T (lineMap (K' + P ∘L (K - K')) K' t) a =
      T a + K' (j a) + (1 - t) • P ((K - K') (j a)) := by
  rw [perturbed_apply, lineMap_apply_module', _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply]
  module

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- A symmetry of two operators commutes with the difference of their terms. -/
private theorem sub_apply_comm (hj : Function.Injective j) {R : 𝓗 →L[ℝ] 𝓗}
    (hRK : ∀ a, ∃ b, j b = R (j a) ∧ T b + K (j b) = R (T a + K (j a)))
    (hRK' : ∀ a, ∃ b, j b = R (j a) ∧ T b + K' (j b) = R (T a + K' (j a))) (a : X) :
    (K - K') (R (j a)) = R ((K - K') (j a)) := by
  obtain ⟨b, h1, h2⟩ := hRK a
  obtain ⟨c, h3, h4⟩ := hRK' a
  obtain rfl := hj (h1.trans h3.symm)
  rw [_root_.sub_apply, _root_.sub_apply, ← h1, ← add_sub_add_left_eq_sub _ _ (T b), h2, h4,
    ← map_sub, add_sub_add_left_eq_sub]

/-- **The flow on the range of a projection is even** if a symmetry of order four commutes with the
operators and its square is minus the identity on this range. -/
theorem Reduces.even_boundedFlow (h : Reduces j T P) (hT : CompactResolvent j T)
    (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗) (hPK : ∀ v, P (K v) = K (P v))
    (hPK' : ∀ v, P (K' v) = K' (P v)) (R : 𝓗 →L[ℝ] 𝓗) (hR : ∀ v, R (R (R (R v))) = v)
    (hPR : ∀ v, P (R v) = R (P v)) (hRP : ∀ v, R (R (P v)) = -P v)
    (hRK : ∀ a, ∃ b, j b = R (j a) ∧ T b + K (j b) = R (T a + K (j a)))
    (hRK' : ∀ a, ∃ b, j b = R (j a) ∧ T b + K' (j b) = R (T a + K' (j a))) :
    Even (boundedFlow j T (P ∘L K) (P ∘L K')) := by
  rw [h.boundedFlow_comp_comp hT hK hK' hPK hPK']
  have hc := sub_apply_comm hT.injective hRK hRK'
  choose f hf1 hf2 using hRK'
  have hM : K' + P ∘L (K - K') ∈ symmOps 𝓗 := add_mem_symmOps hK' fun v w => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.symm, _root_.sub_apply,
      _root_.sub_apply, inner_sub_left, hK, hK', map_sub, hPK, hPK', inner_sub_right]
  refine even_segmentFlow (S := perturbed j T) (C := symmOps 𝓗) convex_symmOps
    (continuous_perturbed j T).continuousOn (fun p hp => compactResolvent_perturbed hT hp) hM hK'
    R.toLinearMap f hR hf1 (fun t _ a => ?_) fun t _ a ha => ?_
  · rw [perturbed_lineMap, perturbed_lineMap, hf2, hf1]
    show _ = R _
    rw [hc, hPR, ← map_smul, ← map_add]
  · have h1 : P (j a) = 0 := by
      have h3 : P (R (R (j a))) = P (j a) := congrArg P ha
      rw [hPR, hPR, hRP, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h3
      exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
    have h2 : P ((K - K') (j a)) = 0 := by
      rw [_root_.sub_apply, map_sub, hPK, hPK', h1, map_zero, map_zero, sub_zero]
    have h3 := perturbed_lineMap (j := j) (T := T) (P := P) (K := K) (K' := K') 0 a
    rw [lineMap_apply_zero, h2, smul_zero] at h3
    rw [perturbed_lineMap, h2, smul_zero, h3]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Flows of a perturbed operator. -/
theorem boundedFlow_perturbed_eq (j T : X →L[ℝ] 𝓗) (L K K' : 𝓗 →L[ℝ] 𝓗) :
    boundedFlow j (perturbed j T L) K K' = boundedFlow j T (L + K) (L + K') :=
  segmentFlow_congr j fun t => ContinuousLinearMap.ext fun a => by
    simp only [perturbed_apply, lineMap_apply_module', _root_.add_apply, _root_.smul_apply,
      _root_.sub_apply]
    module

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- An isometry carries the symmetries of an operator along. -/
theorem exists_conj_of_intertwines (hj : Function.Injective j) {V : 𝓗 ≃ₗᵢ[ℝ] 𝓗}
    (hV : Intertwines j T j T V K) {S R : 𝓗 →L[ℝ] 𝓗} (hR : ∀ v, V (R v) = S (V v))
    (hS : ∀ b, ∃ b', j b' = S (j b) ∧ T b' = S (T b)) (a : X) :
    ∃ a', j a' = R (j a) ∧ T a' + K (j a') = R (T a + K (j a)) := by
  obtain ⟨b, h1, h2⟩ := hV.map a
  obtain ⟨b', h3, h4⟩ := hS b
  obtain ⟨a', h5⟩ := hV.inv b'
  obtain ⟨c, h6, h7⟩ := hV.map a'
  obtain rfl := hj (h6.trans h5.symm)
  exact ⟨a', V.injective (by rw [← h5, h3, h1, hR]), V.injective (by rw [← h7, h4, h2, hR])⟩

/-- **The flow from the transform of an operator by an isometry** `V` is even on the range of a
projection if the conjugate `R` of a symmetry `S` by `V` commutes with the other operator. -/
theorem Reduces.even_boundedFlow_of_conj (h : Reduces j T P) (hT : CompactResolvent j T)
    {V : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (hV : Intertwines j T j T V K) (hPV : ∀ v, P (V v) = V (P v))
    (hK' : K' ∈ symmOps 𝓗) (hPK' : ∀ v, P (K' v) = K' (P v)) {S R Θ : 𝓗 →L[ℝ] 𝓗}
    (hR : ∀ v, V (R v) = S (V v)) (hS : ∀ b, ∃ b', j b' = S (j b) ∧ T b' = S (T b))
    (hPS : ∀ v, P (S v) = S (P v)) (hSS : ∀ v, S (S v) = -Θ v) (hΘ : ∀ v, Θ (Θ v) = v)
    (hVΘ : ∀ v, Θ (V v) = V (Θ v)) (hΘP : ∀ v, Θ (P v) = P v)
    (hRK' : ∀ a, ∃ b, j b = R (j a) ∧ T b + K' (j b) = R (T a + K' (j a))) :
    Even (boundedFlow j T (P ∘L K) (P ∘L K')) := by
  have h1 : ∀ v, R (R v) = -Θ v := fun v => V.injective (by rw [hR, hR, hSS, hVΘ, map_neg])
  exact h.even_boundedFlow hT (hV.mem_symmOps hT hT) hK' (h.apply_comm h hT hV hPV) hPK' R
    (fun v => by rw [h1, h1, map_neg, neg_neg, hΘ])
    (fun v => V.injective (by rw [← hPV, hR, hPS, hPV, hR])) (fun v => by rw [h1, hΘP])
    (exists_conj_of_intertwines hT.injective hV hR hS) hRK'

/-- The flow to the transform of an operator in three steps. -/
theorem Reduces.even_boundedFlow_add (h : Reduces j T P) (hT : CompactResolvent j T)
    {V : 𝓗 ≃ₗᵢ[ℝ] 𝓗} {L : 𝓗 →L[ℝ] 𝓗} (hV : Intertwines j T j T V L)
    (hPV : ∀ v, P (V v) = V (P v)) (hK : K ∈ symmOps 𝓗) (hPK : ∀ v, P (K v) = K (P v))
    (hK' : K' ∈ symmOps 𝓗) (hPK' : ∀ v, P (K' v) = K' (P v))
    (h1 : Even (boundedFlow j T (P ∘L K) 0)) (h2 : Even (boundedFlow j T (P ∘L L) (P ∘L K'))) :
    Even (boundedFlow j T (P ∘L K) (P ∘L K') + boundedFlow j T 0 (P ∘L L)) := by
  have h3 := h.comp_mem_symmOps hK hPK
  have h4 := h.comp_mem_symmOps hK' hPK'
  have h5 := h.comp_mem_symmOps (hV.mem_symmOps hT hT) (h.apply_comm h hT hV hPV)
  rw [← boundedFlow_add hT h3 zero_mem_symmOps h4, ← boundedFlow_add hT zero_mem_symmOps h5 h4,
    add_assoc, add_right_comm, ← two_mul]
  exact h1.add ((even_two_mul _).add h2)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- An isometry which commutes with an operator. -/
theorem exists_apply_of_intertwines {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (hU : Intertwines j T j T U K)
    (hK : ∀ v, U (K v) + K' (U v) = U (K' v)) (δ : ℝ) (a : X) :
    ∃ a', j a' = U (j a) ∧ T a' + (K' + δ • .id ℝ _) (j a') =
      U (T a + (K' + δ • .id ℝ _) (j a)) := by
  obtain ⟨b, h1, h2⟩ := hU.map a
  refine ⟨b, h1, ?_⟩
  simp only [h1, h2, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_add,
    map_smul, ← hK]
  abel

/-- **The flow between two terms on a direct sum** of reducing subspaces. -/
theorem boundedFlow_sub_eq_sum {ι : Type*} [Fintype ι] {Q : ι → 𝓗 →L[ℝ] 𝓗}
    (hQ : ∀ i, Reduces j T (Q i)) (horth : ∀ i k, i ≠ k → ∀ v, Q i (Q k v) = 0)
    (hP : ∀ v, P v = ∑ i, Q i v) (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗)
    (hK' : K' ∈ symmOps 𝓗) (hQK : ∀ i v, Q i (K v) = K (Q i v))
    (hQK' : ∀ i v, Q i (K' v) = K' (Q i v)) :
    boundedFlow j T 0 (P ∘L K') - boundedFlow j T 0 (P ∘L K) =
      ∑ i, boundedFlow j T (Q i ∘L K) (Q i ∘L K') := by
  have h1 : ∀ K : 𝓗 →L[ℝ] 𝓗, P ∘L K = ∑ i, Q i ∘L K := fun K => ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.comp_apply, hP, FunLike.coe_sum, Finset.sum_apply]
    rfl
  have h2 := fun i (_ : i ∈ Finset.univ) => hQ i
  have h3 := fun i (_ : i ∈ Finset.univ) k (_ : k ∈ Finset.univ) => horth i k
  rw [h1, h1, boundedFlow_sum Finset.univ h2 h3 hT hK fun i _ => hQK i,
    boundedFlow_sum Finset.univ h2 h3 hT hK' fun i _ => hQK' i, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (eq_sub_of_add_eq' (boundedFlow_add hT zero_mem_symmOps
    ((hQ i).comp_mem_symmOps hK (hQK i)) ((hQ i).comp_mem_symmOps hK' (hQK' i)))).symm

end FurtherProofs.PropertyP
