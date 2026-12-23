/-
The spectral flow on an orthogonal sum.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.InvolutionFlow

/-!
# Flows on orthogonal sums

Let a Hilbert space be the orthogonal sum of finitely many Hilbert spaces, and let an operator with
compact resolvent be the sum of such operators on the parts.  If a bounded term respects the parts,
then its flow is the sum of the flows on the parts, and the operator with this term is injective if
the operators on the parts are.

## Main definition

* `FurtherProofs.PropertyP.IsOperatorSum`: an operator on an orthogonal sum.

## Main results

* `FurtherProofs.PropertyP.IsOperatorSum.boundedFlow_eq_sum`: the flow.
* `FurtherProofs.PropertyP.IsOperatorSum.injective_perturbed`: injective operators.
-/

open ContinuousLinearMap (adjoint)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow SpectralFlow.CompactResolvent FarTopology.InstantonClosed

variable {α X 𝓗 : Type*} {Y 𝓚 : α → Type*} [Fintype α] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [∀ a, NormedAddCommGroup (Y a)] [∀ a, NormedSpace ℝ (Y a)]
  [∀ a, NormedAddCommGroup (𝓚 a)] [∀ a, InnerProductSpace ℝ (𝓚 a)]

/-- The operator `T` with the inclusion `j` of its domain is the orthogonal sum of the operators
`T' a` with the inclusions `j' a`, where `U` and `V` give the parts of the elements. -/
structure IsOperatorSum (j T : X →L[ℝ] 𝓗) (j' T' : ∀ a, Y a →L[ℝ] 𝓚 a) (U : X ≃L[ℝ] ∀ a, Y a)
    (V : 𝓗 ≃L[ℝ] ∀ a, 𝓚 a) : Prop where
  inner_eq (v w : 𝓗) : ⟪v, w⟫ = ∑ a, ⟪V v a, V w a⟫
  value_eq (x : X) (a : α) : V (j x) a = j' a (U x a)
  apply_eq (x : X) (a : α) : V (T x) a = T' a (U x a)

variable {j T : X →L[ℝ] 𝓗} {j' T' : ∀ a, Y a →L[ℝ] 𝓚 a} {U : X ≃L[ℝ] ∀ a, Y a}
  {V : 𝓗 ≃L[ℝ] ∀ a, 𝓚 a} {K : 𝓗 →L[ℝ] 𝓗} {K' : ∀ a, 𝓚 a →L[ℝ] 𝓚 a}

namespace IsOperatorSum

variable (h : IsOperatorSum j T j' T' U V)
include h

/-- **Injective operators** on the parts give an injective operator. -/
theorem injective_perturbed (hK : ∀ v a, V (K v) a = K' a (V v a))
    (hK' : ∀ a, Function.Injective (perturbed (j' a) (T' a) (K' a))) :
    Function.Injective (perturbed j T K) := fun x y hxy => U.injective (funext fun a => hK' a (by
  have h1 : ∀ x, perturbed (j' a) (T' a) (K' a) (U x a) = V (perturbed j T K x) a := fun x => by
    rw [perturbed_apply, perturbed_apply, map_add, Pi.add_apply, h.apply_eq, hK, h.value_eq]
  rw [h1, h1, hxy]))

variable [DecidableEq α]

/-- The inclusion of a part. -/
private def incl (a : α) : 𝓚 a →ₗᵢ[ℝ] 𝓗 where
  toLinearMap := V.symm.toLinearMap ∘ₗ LinearMap.single ℝ 𝓚 a
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h.inner_eq,
      Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp

private theorem apply_incl (a b : α) (v : 𝓚 a) : V (h.incl a v) b = Pi.single (M := 𝓚) a v b :=
  congrFun (V.apply_symm_apply _) b

private theorem inner_incl (a : α) (v : 𝓚 a) (w : 𝓗) : ⟪h.incl a v, w⟫ = ⟪v, V w a⟫ := by
  rw [h.inner_eq, Finset.sum_eq_single a]
  · rw [h.apply_incl, Pi.single_eq_same]
  · intro b _ hb
    rw [h.apply_incl, Pi.single_eq_of_ne hb, inner_zero_left]
  · simp

omit [DecidableEq α] in
/-- A term which respects the parts is symmetric on them. -/
private theorem mem_symmOps (hK : ∀ v a, V (K v) a = K' a (V v a)) (hKs : K ∈ symmOps 𝓗) (a : α) :
    K' a ∈ symmOps (𝓚 a) := fun v w => by
  classical
  have h2 : ∀ v, V (h.incl a v) a = v := fun v => by rw [h.apply_incl, Pi.single_eq_same]
  conv_lhs => rw [← h2 v, ← hK]
  conv_rhs => rw [← h2 w, ← hK]
  rw [real_inner_comm, ← h.inner_incl, ← h.inner_incl, ← hKs, real_inner_comm]

variable [CompleteSpace X] [CompleteSpace 𝓗] [∀ a, CompleteSpace (Y a)] [∀ a, CompleteSpace (𝓚 a)]

/-- The flow of a term on one part. -/
private theorem boundedFlow_eq_of_part (hT : CompactResolvent j T)
    (hT' : ∀ a, CompactResolvent (j' a) (T' a)) {a : α} (hK : K ∈ symmOps 𝓗) {L : 𝓚 a →L[ℝ] 𝓚 a}
    (hL : L ∈ symmOps (𝓚 a)) (hKL : ∀ v, K v = h.incl a (L (V v a))) :
    boundedFlow j T 0 K = boundedFlow (j' a) (T' a) 0 L := by
  let i := h.incl a
  let p : 𝓗 →L[ℝ] 𝓚 a := (ContinuousLinearMap.proj a).comp V.toContinuousLinearMap
  let s : Y a →L[ℝ] X := U.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℝ Y a)
  let r : X →L[ℝ] Y a := (ContinuousLinearMap.proj a).comp U.toContinuousLinearMap
  have hp : adjoint i.toContinuousLinearMap = p :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun w v => by
      rw [real_inner_comm]
      exact (h.inner_incl a v w).symm.trans (real_inner_comm _ _)).symm
  have hU : ∀ y b, U (s y) b = Pi.single (M := Y) a y b := fun y b =>
    congrFun (U.apply_symm_apply _) b
  have hs : ∀ y, j (s y) = i (j' a y) := fun y => V.injective (funext fun b => by
    rw [h.value_eq, h.apply_incl, hU]
    rcases eq_or_ne b a with rfl | hab
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab, map_zero])
  have hTs : ∀ y, T (s y) = i (T' a y) := fun y => V.injective (funext fun b => by
    rw [h.apply_eq, h.apply_incl, hU]
    rcases eq_or_ne b a with rfl | hab
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab, map_zero])
  have e1 : boundedFlow (j' a) (T' a) 0 L =
      segmentFlow (j' a) (fun t : ℝ => perturbed (j' a) (T' a) (t • L)) 0 1 :=
    segmentFlow_congr (j' a) fun t => by simp [AffineMap.lineMap_apply_module']
  have e2 : boundedFlow j T 0 K = segmentFlow j (fun t : ℝ => perturbed j T (t • K)) 0 1 :=
    segmentFlow_congr j fun t => by simp [AffineMap.lineMap_apply_module']
  rw [e1, e2]
  refine segmentFlow_eq_of_blockDiagonal i s r hs (hp ▸ fun x => h.value_eq x a)
    convex_univ (fun t _ => compactResolvent_perturbed hT (smul_mem_symmOps hK t))
    ((continuous_perturbed (j' a) (T' a)).comp (by fun_prop)).continuousOn
    (fun t _ => compactResolvent_perturbed (hT' a) (smul_mem_symmOps hL t)) T (fun t _ x => ?_)
    (fun x hx => ?_) (Set.mem_univ 0) (Set.mem_univ 1)
  · show T x + t • K (j x) = i (T' a (r x) + t • L (j' a (r x))) + T (x - s (r x))
    rw [hKL, h.value_eq, map_sub, hTs, map_add, map_smul]
    show _ = i (T' a (r x)) + t • i (L (j' a (U x a))) + _
    abel
  · rw [hp]
    exact (h.apply_eq x a).trans ((congrArg (T' a) hx).trans (map_zero _))

omit [DecidableEq α] in
private theorem boundedFlow_zero_eq_sum (hK : ∀ v a, V (K v) a = K' a (V v a))
    (hT : CompactResolvent j T)
    (hT' : ∀ a, CompactResolvent (j' a) (T' a)) (hKs : K ∈ symmOps 𝓗) :
    boundedFlow j T 0 K = ∑ a, boundedFlow (j' a) (T' a) 0 (K' a) := by
  classical
  let Q : α → 𝓗 →L[ℝ] 𝓗 := fun a => (h.incl a).toContinuousLinearMap ∘L
    (ContinuousLinearMap.proj a).comp V.toContinuousLinearMap
  have hQa : ∀ a v b, V (Q a v) b = Pi.single (M := 𝓚) a (V v a) b := fun a v b =>
    h.apply_incl a b _
  have hQK : ∀ a v, Q a (K v) = K (Q a v) := fun a v => V.injective (funext fun b => by
    rw [hQa, hK, hK, hQa]
    rcases eq_or_ne b a with rfl | hab
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab, map_zero])
  have hQs : ∀ a v w, ⟪Q a v, w⟫ = ⟪v, Q a w⟫ := fun a v w => by
    rw [real_inner_comm _ v]
    exact (h.inner_incl a _ w).trans ((real_inner_comm _ _).trans (h.inner_incl a _ v).symm)
  have hQ : ∀ a, Reduces j T (Q a) := fun a =>
    { idem := fun v => V.injective (funext fun b => by
        rw [hQa, hQa, hQa, Pi.single_eq_same])
      symm := hQs a
      map := fun x => ⟨U.symm (Pi.single a (U x a)), V.injective (funext fun b => by
          rw [h.value_eq, hQa, h.value_eq, U.apply_symm_apply]
          rcases eq_or_ne b a with rfl | hab
          · rw [Pi.single_eq_same, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab, map_zero]),
        V.injective (funext fun b => by
          rw [h.apply_eq, hQa, h.apply_eq, U.apply_symm_apply]
          rcases eq_or_ne b a with rfl | hab
          · rw [Pi.single_eq_same, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab, map_zero])⟩ }
  have hsum : ∀ v, ∑ a, Q a v = v := fun v => V.injective (funext fun b => by
    rw [map_sum, Finset.sum_apply]
    simp only [hQa]
    rw [Finset.sum_eq_single b (fun a _ hab => Pi.single_eq_of_ne hab.symm _)
      fun hb => absurd (Finset.mem_univ b) hb, Pi.single_eq_same])
  have h1 : ∑ a, Q a ∘L K = K := ContinuousLinearMap.ext fun v => by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact hsum (K v)
  rw [← h1, boundedFlow_sum Finset.univ (fun a _ => hQ a) (fun a _ b _ hab v =>
    V.injective (funext fun c => by
      rw [hQa, hQa, Pi.single_eq_of_ne hab, Pi.single_zero, map_zero])) hT hKs fun a _ => hQK a]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hQKs : Q a ∘L K ∈ symmOps 𝓗 := fun v w => ((hQs a _ w).trans (hKs v _)).trans
    (congrArg (inner ℝ v) (hQK a w).symm)
  exact h.boundedFlow_eq_of_part hT hT' hQKs (h.mem_symmOps hK hKs a) fun v =>
    congrArg (h.incl a) (hK v a)

omit [DecidableEq α] in
/-- **The flow on an orthogonal sum** is the sum of the flows on the parts. -/
theorem boundedFlow_eq_sum (hT : CompactResolvent j T)
    (hT' : ∀ a, CompactResolvent (j' a) (T' a)) {K₀ : 𝓗 →L[ℝ] 𝓗} {K₀' : ∀ a, 𝓚 a →L[ℝ] 𝓚 a}
    (hK₀ : ∀ v a, V (K₀ v) a = K₀' a (V v a)) (hK₀s : K₀ ∈ symmOps 𝓗)
    (hK : ∀ v a, V (K v) a = K' a (V v a)) (hKs : K ∈ symmOps 𝓗) :
    boundedFlow j T K₀ K = ∑ a, boundedFlow (j' a) (T' a) (K₀' a) (K' a) := by
  have h1 := boundedFlow_add hT zero_mem_symmOps hK₀s hKs
  rw [h.boundedFlow_zero_eq_sum hK₀ hT hT' hK₀s, h.boundedFlow_zero_eq_sum hK hT hT' hKs,
    ← Finset.sum_congr rfl fun a _ => boundedFlow_add (hT' a) zero_mem_symmOps
      (h.mem_symmOps hK₀ hK₀s a) (h.mem_symmOps hK hKs a), Finset.sum_add_distrib] at h1
  exact add_left_cancel h1

end IsOperatorSum

end FurtherProofs.PropertyP
