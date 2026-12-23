/-
The spectral flow of an isometry on a reducing subspace which another isometry carries to its
complement.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeFlow
import Canon.Lemmas.SpectralFlow.CompactResolvent.Reducing

/-!
# Flows on reducing subspaces

An orthogonal projection `P` reduces an operator `T` with compact resolvent if it commutes with it.
An isometry `U` which commutes with `P` and carries `T` to `T + K` has a part on the range of `P`,
with the term `P K`.  If a further isometry, which commutes with `U` and changes `T` by a bounded
term, carries the range of `P` onto its complement, then the flow from `T` to `T + K` is twice that
from `T` to `T + P K`.

On functions on a double covering `P` is the projection on the even functions and the further
isometry the multiplication by an odd function of absolute value one.

## Main definitions

* `FurtherProofs.PropertyP.Reduces j T P`: the projection commutes with the operator.

## Main results

* `FurtherProofs.PropertyP.Reduces.boundedFlow_eq_two_mul`: the flow on the range is one half.
-/

open Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow SpectralFlow.CompactResolvent FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The orthogonal projection `P` preserves the domain of `T` and commutes with `T`. -/
structure Reduces (j T : X →L[ℝ] 𝓗) (P : 𝓗 →L[ℝ] 𝓗) : Prop where
  idem (v : 𝓗) : P (P v) = P v
  symm : P ∈ symmOps 𝓗
  map (a : X) : ∃ b, j b = P (j a) ∧ T b = P (T a)

namespace Reduces

variable {j T : X →L[ℝ] 𝓗} {P K N : 𝓗 →L[ℝ] 𝓗} {U V : 𝓗 ≃ₗᵢ[ℝ] 𝓗}

/-- The norm of the two parts of a vector. -/
private theorem norm_sq_eq (h : Reduces j T P) (v : 𝓗) : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
  have h0 : ⟪P v, v - P v⟫ = 0 := by
    rw [h.symm, map_sub, h.idem, sub_self, inner_zero_right]
  have h1 := norm_add_sq_real (P v) (v - P v)
  rw [h0, add_sub_cancel] at h1
  linarith

/-- The part of an isometry on the range of the projection. -/
private def part (h : Reduces j T P) (hU : ∀ v, P (U v) = U (P v)) : 𝓗 ≃ₗᵢ[ℝ] 𝓗 where
  toFun v := U (P v) + (v - P v)
  invFun v := U.symm (P v) + (v - P v)
  map_add' v w := by simp only [map_add]; abel
  map_smul' c v := by simp only [map_smul, RingHom.id_apply, smul_add, smul_sub]
  left_inv v := by
    have h1 : P (U (P v) + (v - P v)) = U (P v) := by
      rw [map_add, hU, h.idem, map_sub, h.idem, sub_self, add_zero]
    beta_reduce
    rw [h1, U.symm_apply_apply]
    abel
  right_inv v := by
    have h0 : P (U.symm (P v)) = U.symm (P v) := U.injective (by
      rw [← hU, U.apply_symm_apply, h.idem])
    have h1 : P (U.symm (P v) + (v - P v)) = U.symm (P v) := by
      rw [map_add, h0, map_sub, h.idem, sub_self, add_zero]
    beta_reduce
    rw [h1, U.apply_symm_apply]
    abel
  norm_map' v := by
    have h1 : P (U (P v) + (v - P v)) = U (P v) := by
      rw [map_add, hU, h.idem, map_sub, h.idem, sub_self, add_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    show ‖U (P v) + (v - P v)‖ ^ 2 = ‖v‖ ^ 2
    rw [h.norm_sq_eq (U (P v) + (v - P v)), h1, add_sub_cancel_left, U.norm_map,
      ← h.norm_sq_eq]

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- The projection lifts to the domain. -/
theorem exists_lift (h : Reduces j T P) (hT : CompactResolvent j T) :
    ∃ Q : X →L[ℝ] X, (∀ a, j (Q a) = P (j a)) ∧ ∀ a, T (Q a) = P (T a) := by
  choose f hf1 hf2 using h.map
  obtain ⟨C, hC, hb⟩ := hT.exists_norm_le
  let L : X →ₗ[ℝ] X :=
    { toFun := f
      map_add' := fun a b => hT.injective (by simp [hf1])
      map_smul' := fun c a => hT.injective (by simp [hf1]) }
  refine ⟨L.mkContinuous (C * (‖P ∘L T‖ + ‖P ∘L j‖)) fun a => ?_, hf1, hf2⟩
  refine (hb _).trans ?_
  rw [mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
  · exact (congrArg norm (hf2 a)).trans_le ((P ∘L T).le_opNorm a)
  · exact (congrArg norm (hf1 a)).trans_le ((P ∘L j).le_opNorm a)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The complementary projection. -/
theorem compl (h : Reduces j T P) : Reduces j T (ContinuousLinearMap.id ℝ 𝓗 - P) where
  idem v := by simp [h.idem]
  symm v w := by simp [inner_sub_left, inner_sub_right, h.symm v w]
  map a := by
    obtain ⟨b, hb1, hb2⟩ := h.map a
    exact ⟨a - b, by simp [hb1], by simp [hb2]⟩

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The product of two projections which commute. -/
theorem comp (h : Reduces j T P) {P' : 𝓗 →L[ℝ] 𝓗} (h' : Reduces j T P')
    (hPP' : ∀ v, P (P' v) = P' (P v)) : Reduces j T (P ∘L P') where
  idem v := by simp [hPP', h.idem, h'.idem]
  symm v w := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.symm, h'.symm, hPP']
  map a := by
    obtain ⟨b, h1, h2⟩ := h'.map a
    obtain ⟨c, h3, h4⟩ := h.map b
    exact ⟨c, by rw [h3, h1]; rfl, by rw [h4, h2]; rfl⟩

omit [CompleteSpace X] in
/-- The term of an isometry which carries a reducing projection to another one commutes with it. -/
theorem apply_comm (h : Reduces j T P) {P' : 𝓗 →L[ℝ] 𝓗} (h' : Reduces j T P')
    (hT : CompactResolvent j T) (hU : Intertwines j T j T U K) (hPU : ∀ v, P (U v) = U (P' v))
    (v : 𝓗) : P' (K v) = K (P' v) := by
  have hK := hU.mem_symmOps hT hT
  have h0 : ∀ a, P' (K (j a)) = K (P' (j a)) := fun a => by
    obtain ⟨b, hb1, hb2⟩ := h'.map a
    obtain ⟨a', h1, h2⟩ := hU.map a
    obtain ⟨b', h3, h4⟩ := hU.map b
    obtain ⟨c, h5, h6⟩ := h.map a'
    obtain rfl : b' = c := hT.injective (by rw [h3, h5, h1, hPU, hb1])
    rw [h6, h2, hPU, hb2, hb1, map_add] at h4
    exact add_left_cancel (U.injective h4)
  refine sub_eq_zero.1 (hT.eq_zero_of_forall_inner_incl fun a => ?_)
  rw [inner_sub_left, h'.symm, hK, hK, h'.symm, h0, sub_self]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The part of an isometry on the range of the projection has the part of its term there. -/
private theorem exists_part (h : Reduces j T P) (hU : Intertwines j T j T U K)
    (hPU : ∀ v, P (U v) = U (P v)) (hPK : ∀ v, P (K v) = K (P v)) :
    Intertwines j T j T (h.part hPU) (P ∘L K) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := h.map a
    obtain ⟨c, hc1, hc2⟩ := hU.map b
    refine ⟨c + (a - b), ?_, ?_⟩
    · rw [map_add, map_sub, hc1, hb1]
      rfl
    · have h1 : P (T a + (P ∘L K) (j a)) = P (T a) + K (P (j a)) := by
        rw [map_add, ContinuousLinearMap.comp_apply, h.idem, hPK]
      show _ = U (P (T a + (P ∘L K) (j a))) + (T a + (P ∘L K) (j a) - P (T a + (P ∘L K) (j a)))
      rw [h1, map_add, map_sub, hc2, hb1, hb2, ContinuousLinearMap.comp_apply, hPK]
      abel
  · obtain ⟨b, hb1, -⟩ := h.map a
    obtain ⟨c, hc⟩ := hU.inv b
    obtain ⟨d, hd, -⟩ := h.map c
    refine ⟨d + (a - b), ?_⟩
    have h1 : P (j (d + (a - b))) = j d := by
      rw [map_add, map_sub, map_add, map_sub, hd, hb1, h.idem, h.idem, sub_self, add_zero]
    show _ = U (P (j (d + (a - b)))) + (j (d + (a - b)) - P (j (d + (a - b))))
    rw [h1, hd, ← hPU, ← hc, hb1, h.idem, map_add, map_sub, hb1, hd]
    abel

/-- **Two parts of a term** have their flows one after the other. -/
theorem boundedFlow_eq_add (h : Reduces j T P) (hT : CompactResolvent j T)
    (hK : K ∈ symmOps 𝓗) (hPK : ∀ v, P (K v) = K (P v)) :
    boundedFlow j T 0 K = boundedFlow j T 0 (P ∘L K) + boundedFlow j T 0 (K - P ∘L K) := by
  have h1 : P ∘L K ∈ symmOps 𝓗 := fun v w => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.symm, hK, hPK]
  have h2 : K - P ∘L K ∈ symmOps 𝓗 := fun v w => by
    rw [_root_.sub_apply, _root_.sub_apply, inner_sub_left, inner_sub_right, hK, h1]
  rw [← boundedFlow_add hT zero_mem_symmOps h1 hK]
  congr 1
  obtain ⟨Q, hQ1, hQ2⟩ := h.compl.exists_lift hT
  have hQ : ∀ a, j (Q a) = j a - P (j a) := hQ1
  have e1 : boundedFlow j T (P ∘L K) K =
      segmentFlow j (fun t : ℝ => perturbed j T (P ∘L K + t • (K - P ∘L K))) 0 1 :=
    segmentFlow_congr j fun t => by simp [lineMap_apply_module', add_comm]
  have e2 : boundedFlow j T 0 (K - P ∘L K) =
      segmentFlow j (fun t : ℝ => perturbed j T (t • (K - P ∘L K))) 0 1 :=
    segmentFlow_congr j fun t => by simp [lineMap_apply_module']
  rw [e1, e2]
  refine segmentFlow_eq_of_reducing (ContinuousLinearMap.id ℝ 𝓗 - P) Q h.compl.idem h.compl.symm
    hQ1 convex_univ ((continuous_perturbed j T).comp (by fun_prop)).continuousOn
    (fun t _ => compactResolvent_perturbed hT (add_mem_symmOps h1 (smul_mem_symmOps h2 t)))
    (fun t _ => compactResolvent_perturbed hT (smul_mem_symmOps h2 t)) (fun t _ a => ?_)
    (fun t _ a => ?_) (fun t _ a => ?_) (mem_univ 0) (mem_univ 1) (fun t _ a => ?_)
    fun t _ a => ?_
  all_goals simp [perturbed_apply, hQ, hQ2, hPK, h.idem]
  all_goals abel

/-- **The flow on the range is one half.**  The isometry `V` changes the operator by a bounded term,
commutes with `U` and carries the complement of the range of `P` to the range. -/
theorem boundedFlow_eq_two_mul (h : Reduces j T P) (hT : CompactResolvent j T)
    (hU : Intertwines j T j T U K) (hPU : ∀ v, P (U v) = U (P v)) (hV : Intertwines j T j T V N)
    (hPV : ∀ v, P (V v) = V (v - P v)) (hUV : ∀ v, U (V v) = V (U v)) :
    boundedFlow j T 0 K = 2 * boundedFlow j T 0 (P ∘L K) := by
  have hK := hU.mem_symmOps hT hT
  have hN := hV.mem_symmOps hT hT
  have hPK := h.apply_comm h hT hU hPU
  have hPN : ∀ v, P (N v) = N (P v) := fun v => by
    have h1 := h.apply_comm h.compl hT hV hPV v
    simpa using h1
  have hV' : ∀ v, P (V.symm v) = V.symm (v - P v) := fun v => V.injective (by
    rw [V.apply_symm_apply, ← V.apply_symm_apply v, hPV]
    simp)
  -- the terms of the two products agree
  have hterm : K + conjOp U N = N + conjOp V K :=
    Intertwines.unique hT hT (fun v => (hUV v).symm) (hU.trans hV) (hV.trans hU)
  -- the other part of the flow
  have h1 : boundedFlow j T 0 (K - P ∘L K) =
      boundedFlow j (perturbed j T N) 0 (P ∘L (K + conjOp U N - N)) := by
    have h2 : K - P ∘L K ∈ symmOps 𝓗 := fun v w => by
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right]
      rw [hK, h.symm, hK, hPK]
    rw [← hV.boundedFlow_map hT hT zero_mem_symmOps h2]
    refine segmentFlow_congr j fun t => ContinuousLinearMap.ext fun a => ?_
    rw [hterm, add_sub_cancel_left]
    simp [perturbed_apply, lineMap_apply_module', hV', add_assoc, add_comm (N _)]
  rw [h.boundedFlow_eq_add hT hK hPK, h1, two_mul, add_right_inj]
  -- a homotopy of the operator
  have hU' : ∀ s : ℝ, Intertwines j (perturbed j T (s • N)) j (perturbed j T (s • N)) U
      (K + s • (conjOp U N - N)) := fun s => by
    refine ⟨fun a => ?_, hU.inv⟩
    obtain ⟨b, hb1, hb2⟩ := hU.map a
    refine ⟨b, hb1, ?_⟩
    simp only [perturbed_apply, hb1, hb2, map_add, map_smul, map_sub, _root_.add_apply,
      _root_.smul_apply, _root_.sub_apply, conjOp_apply, LinearIsometryEquiv.apply_symm_apply]
    module
  have hred : ∀ s : ℝ, Reduces j (perturbed j T (s • N)) P := fun s => by
    refine ⟨h.idem, h.symm, fun a => ?_⟩
    obtain ⟨b, hb1, hb2⟩ := h.map a
    exact ⟨b, hb1, by simp [perturbed_apply, hb1, hb2, hPN]⟩
  have hcr : ∀ s : ℝ, CompactResolvent j (perturbed j T (s • N)) := fun s =>
    compactResolvent_perturbed hT (smul_mem_symmOps hN s)
  have h3 := Intertwines.flow_eq_of_operator_homotopy (Ts := fun s : ℝ => perturbed j T (s • N))
    (Ks := fun s : ℝ => P ∘L (K + s • (conjOp U N - N))) (U := h.part hPU) (fun s _ => hcr s)
    ((continuous_perturbed j T).comp (by fun_prop)).continuousOn
    (by fun_prop) fun s _ => (hred s).exists_part (hU' s) hPU
      ((hred s).apply_comm (hred s) (hcr s) (hU' s) hPU)
  simp only [zero_smul, one_smul, perturbed_zero, add_zero, ← add_sub_assoc] at h3
  exact h3.symm

/-- **The flow on the common range of two projections** is one half of that on the range of the
first if there is an isometry as above for the second which commutes with the first. -/
theorem boundedFlow_comp_eq_two_mul (h : Reduces j T P) {P' : 𝓗 →L[ℝ] 𝓗} (h' : Reduces j T P')
    (hT : CompactResolvent j T) (hU : Intertwines j T j T U K) (hPU : ∀ v, P (U v) = U (P v))
    (hPU' : ∀ v, P' (U v) = U (P' v)) (hV : Intertwines j T j T V N)
    (hPV' : ∀ v, P' (V v) = V (v - P' v)) (hUV : ∀ v, U (V v) = V (U v))
    (hPP' : ∀ v, P (P' v) = P' (P v)) (hPV : ∀ v, P (V v) = V (P v)) :
    boundedFlow j T 0 (P ∘L K) = 2 * boundedFlow j T 0 (P' ∘L P ∘L K) := by
  refine h'.boundedFlow_eq_two_mul hT (h.exists_part hU hPU (h.apply_comm h hT hU hPU))
    (fun v => ?_) hV hPV' fun v => ?_
  · show P' (U (P v) + (v - P v)) = U (P (P' v)) + (P' v - P (P' v))
    simp only [map_add, map_sub, hPU', hPP']
  · show U (P (V v)) + (V v - P (V v)) = V (U (P v) + (v - P v))
    simp only [map_add, map_sub, hUV, hPV]

/-- **The flow on the common range of two projections is one fourth** if there is an isometry as
above for each of them which commutes with the other. -/
theorem boundedFlow_eq_four_mul (h : Reduces j T P) {P' N' : 𝓗 →L[ℝ] 𝓗} {V' : 𝓗 ≃ₗᵢ[ℝ] 𝓗}
    (h' : Reduces j T P') (hT : CompactResolvent j T) (hU : Intertwines j T j T U K)
    (hPU : ∀ v, P (U v) = U (P v)) (hPU' : ∀ v, P' (U v) = U (P' v))
    (hV : Intertwines j T j T V N) (hV' : Intertwines j T j T V' N')
    (hPV : ∀ v, P (V v) = V (v - P v)) (hPV' : ∀ v, P' (V' v) = V' (v - P' v))
    (hUV : ∀ v, U (V v) = V (U v)) (hUV' : ∀ v, U (V' v) = V' (U v))
    (hPP' : ∀ v, P (P' v) = P' (P v)) (hV'P : ∀ v, P (V' v) = V' (P v)) :
    boundedFlow j T 0 K = 4 * boundedFlow j T 0 (P' ∘L P ∘L K) := by
  rw [h.boundedFlow_eq_two_mul hT hU hPU hV hPV hUV,
    h.boundedFlow_comp_eq_two_mul h' hT hU hPU hPU' hV' hPV' hUV' hPP' hV'P]
  ring

end Reduces

end FurtherProofs.PropertyP
