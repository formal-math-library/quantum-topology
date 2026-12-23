/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Frames
import Canon.Lemmas.KTheory.TensorHilbert
import Canon.Lemmas.KTheory.UnitaryLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tensor products of frames

Conjugation by the unitary operators `u` and `v` of two Hilbert spaces gives conjugation by
`u ⊗ v` on their tensor product.  This is a continuous map of frames, because the operators
`A ⊗ B`, with `A` and `B` of rank one, have the compact operators in their closed span.

## Main results

* `FurtherNotions.TwistedPairing.mem_of_isCompactOperator`: the closed span of the rank one operators.
* `FurtherNotions.TwistedPairing.exists_tensorFrame`: the product of frames.
-/

noncomputable section

open Set KTheory InnerProductSpace

namespace FurtherNotions.TwistedPairing

variable {E₁ E₂ E : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **A closed subspace of operators with all operators of rank one has all compact operators.** -/
theorem mem_of_isCompactOperator {M : Submodule ℂ (E →L[ℂ] E)} (hM : IsClosed (M : Set (E →L[ℂ] E)))
    (h : ∀ x y, rankOne ℂ x y ∈ M) {K : E →L[ℂ] E} (hK : IsCompactOperator K) : K ∈ M := by
  refine hM.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1
    (hK.isCompact_closure_image_closedBall 1).totallyBounded (ε / 2) (half_pos hε)
  let S : Submodule ℂ E := Submodule.span ℂ t
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ htf
  refine ⟨S.starProjection.comp K, ?_, ?_⟩
  · rw [(stdOrthonormalBasis ℂ S).starProjection_eq_sum_rankOne, ContinuousLinearMap.finsetSum_comp]
    refine M.sum_mem fun i _ => ?_
    rw [rankOne_comp]
    exact h _ _
  · refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le fun v hv => ?_
    have hv' : K v ∈ ⋃ y ∈ t, Metric.ball y (ε / 2) :=
      hcov (subset_closure ⟨v, by simp [hv], rfl⟩)
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.1 hv'
    rw [sub_apply, ContinuousLinearMap.comp_apply, Submodule.starProjection_minimal]
    refine (ciInf_le ⟨0, forall_mem_range.2 fun _ => norm_nonneg _⟩
      (⟨y, Submodule.subset_span hy⟩ : S)).trans ?_
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 hvy).le

/-- Every frame is the conjugation by a unitary operator. -/
theorem exists_one_act_eq (ψ : Frame E) : ∃ w, Frame.one.act w = ψ :=
  Frame.exists_act_eq _ _

/-- Unitary operators that give the same frame differ by a scalar. -/
theorem exists_eq_smul_of_one_act_eq {u v : unitary (E →L[ℂ] E)}
    (h : (Frame.one : Frame E).act u = Frame.one.act v) :
    ∃ z : ℂ, (v : E →L[ℂ] E) = z • (u : E →L[ℂ] E) := by
  have h' : (Frame.one : Frame E).act (v * star u) = Frame.one := by
    rw [← Frame.act_mul, ← h, Frame.act_mul, Unitary.mul_star_self, Frame.act_one]
  obtain ⟨z, hz⟩ := (Frame.act_eq_self_iff _ _).1 h'
  refine ⟨z, ?_⟩
  have := congrArg (fun w : E →L[ℂ] E => w * u) hz
  simpa [mul_assoc, Unitary.star_mul_self_of_mem u.2] using this

/-- Unitary operators that differ by a scalar give the same frame. -/
theorem one_act_eq_of_eq_smul {u v : unitary (E →L[ℂ] E)} {z : ℂ}
    (h : (v : E →L[ℂ] E) = z • (u : E →L[ℂ] E)) : (Frame.one : Frame E).act v = Frame.one.act u :=
  Subtype.ext (funext fun T => star_mul_mul_eq_of_eq_smul h T)

/-- The frame of `w`, composed with the conjugation by `u`, is the frame of `u * w`. -/
theorem one_act_conj (u w : unitary (E →L[ℂ] E)) :
    ((Frame.one : Frame E).act w).conj u = Frame.one.act (u * w) :=
  Subtype.ext (funext fun T => by
    simp only [Frame.conj_apply, Frame.act_apply, Frame.one_apply, Submonoid.coe_mul, star_mul,
      mul_assoc])

variable {T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E}
  {θ : unitary (E₁ →L[ℂ] E₁) × unitary (E₂ →L[ℂ] E₂) →* unitary (E →L[ℂ] E)}

omit [CompleteSpace E₂] in
/-- A homomorphism of algebras that acts on the first factor of tensors is continuous. -/
theorem continuous_of_tensor
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : E₁ × E₂ => T q.1 q.2)).topologicalClosure = ⊤)
    {L : (E₁ →L[ℂ] E₁) →ₐ[ℂ] (E →L[ℂ] E)} (hL : ∀ A v w, L A (T v w) = T (A v) w) :
    (∀ A, L (star A) = star (L A)) ∧ Continuous L := by
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  have hs : ∀ A, L (star A) = star (L A) := fun A => ContinuousLinearMap.ext_on hdense
    (forall_mem_range.2 fun q => ext_inner_right ℂ fun z => congrFun (congrArg DFunLike.coe
      (ContinuousLinearMap.ext_on (f := innerSL ℂ (L (star A) (T q.1 q.2)))
        (g := innerSL ℂ (star (L A) (T q.1 q.2))) hdense (forall_mem_range.2 fun r => by
          simp only [innerSL_apply_apply, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left, hL, hT]))) z)
  refine ⟨hs, AddMonoidHomClass.continuous_of_bound L 1 fun A => ?_⟩
  rw [one_mul]
  exact NonUnitalStarAlgHom.norm_apply_le
    ({ L with map_star' := hs } : (E₁ →L[ℂ] E₁) →⋆ₐ[ℂ] (E →L[ℂ] E)) A

/-- **The product of frames**: the conjugations by `u` and `v` give that by `u ⊗ v`, and the map is
continuous. -/
theorem exists_tensorFrame
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : E₁ × E₂ => T q.1 q.2)).topologicalClosure = ⊤)
    (hθ : ∀ u v x y, (θ (u, v) : E →L[ℂ] E) (T x y) =
      T ((u : E₁ →L[ℂ] E₁) x) ((v : E₂ →L[ℂ] E₂) y)) :
    ∃ F : Frame E₁ → Frame E₂ → Frame E,
      (∀ u v, F (Frame.one.act u) (Frame.one.act v) = Frame.one.act (θ (u, v))) ∧
      Continuous fun q : Frame E₁ × Frame E₂ => F q.1 q.2 := by
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  have hext : ∀ {A B : E →L[ℂ] E}, (∀ x y, A (T x y) = B (T x y)) → A = B := fun h =>
    ContinuousLinearMap.ext_on hdense (forall_mem_range.2 fun q => h q.1 q.2)
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  obtain ⟨hLs, hLc⟩ := continuous_of_tensor hT hd hL
  have hT' : ∀ w w' v v', inner ℂ (T.flip w v) (T.flip w' v') = inner ℂ w w' * inner ℂ v v' :=
    fun w w' v v' => by rw [LinearMap.flip_apply, LinearMap.flip_apply, hT, mul_comm]
  have hd' : (Submodule.span ℂ
      (range fun q : E₂ × E₁ => T.flip q.1 q.2)).topologicalClosure = ⊤ := by
    refine le_antisymm le_top (hd.ge.trans (Submodule.topologicalClosure_mono
      (Submodule.span_mono ?_)))
    rintro _ ⟨⟨v, w⟩, rfl⟩
    exact ⟨(w, v), rfl⟩
  obtain ⟨hRs, hRc⟩ := continuous_of_tensor hT' hd' (L := R) fun A v w => hR A w v
  choose w₁ hw₁ using exists_one_act_eq (E := E₁)
  choose w₂ hw₂ using exists_one_act_eq (E := E₂)
  have key : ∀ u v, Frame.one.act (θ (w₁ (Frame.one.act u), w₂ (Frame.one.act v))) =
      Frame.one.act (θ (u, v)) := fun u v => by
    obtain ⟨z, hz⟩ := exists_eq_smul_of_one_act_eq (hw₁ (Frame.one.act u)).symm
    obtain ⟨z', hz'⟩ := exists_eq_smul_of_one_act_eq (hw₂ (Frame.one.act v)).symm
    refine one_act_eq_of_eq_smul (z := z * z') (hext fun x y => ?_)
    rw [hθ, hz, hz', smul_apply, smul_apply, smul_apply, hθ]
    simp [smul_smul, mul_comm]
  refine ⟨fun ψ₁ ψ₂ => Frame.one.act (θ (w₁ ψ₁, w₂ ψ₂)), key, ?_⟩
  have hθ' : ∀ u v, (θ (u, v) : E →L[ℂ] E) = L u * R v := fun u v => hext fun x y => by
    rw [hθ, mul_apply_eq_comp, hR, hL]
  have hF : ∀ (q : Frame E₁ × Frame E₂) A B, (Frame.one.act (θ (w₁ q.1, w₂ q.2))).1 (L A * R B) =
      L (q.1.1 A) * R (q.2.1 B) := fun q A B => hext fun x y => by
    conv_rhs => rw [← hw₁ q.1, ← hw₂ q.2]
    have hs : star (θ (w₁ q.1, w₂ q.2) : E →L[ℂ] E) = θ (star (w₁ q.1), star (w₂ q.2)) := by
      rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
      rfl
    simp only [Frame.act_apply, Frame.one_apply, hs, mul_apply_eq_comp, hθ, hL, hR]
    rfl
  let M : Submodule ℂ (E →L[ℂ] E) :=
    { carrier := {K | Continuous fun q : Frame E₁ × Frame E₂ =>
        (Frame.one.act (θ (w₁ q.1, w₂ q.2))).1 K}
      add_mem' := fun {K K'} h h' => by
        refine (Continuous.add h h').congr fun q => ?_
        simp only [Frame.act_apply, Frame.one_apply, mul_add, add_mul, Pi.add_apply]
      zero_mem' := by simp [Frame.act_apply, Frame.one_apply, continuous_const]
      smul_mem' := fun c K h => by
        refine (h.const_smul c).congr fun q => ?_
        simp only [Frame.act_apply, Frame.one_apply, mul_smul_comm, smul_mul_assoc, Pi.smul_apply] }
  have hM : IsClosed (M : Set (E →L[ℂ] E)) := by
    refine isClosed_of_closure_subset fun K hK => ?_
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨K', hK', hKK⟩ := Metric.mem_closure_iff.1 hK ε hε
    refine ⟨_, hK', fun q => hεu ?_⟩
    rwa [dist_eq_norm, ← Frame.map_sub, Frame.norm_apply, ← dist_eq_norm]
  have hone : ∀ v v' w w', rankOne ℂ (T v w) (T v' w') ∈ M := fun v v' w w' => by
    have h : rankOne ℂ (T v w) (T v' w') = L (rankOne ℂ v v') * R (rankOne ℂ w w') :=
      hext fun x y => by
        simp only [mul_apply_eq_comp, hR, hL, rankOne_apply, map_smul, LinearMap.smul_apply, hT,
          smul_smul, mul_comm]
    rw [h]
    refine Continuous.congr ?_ fun q => (hF q _ _).symm
    exact (hLc.comp ((Frame.continuous_apply (isCompactOperator_rankOne_apply v v')).comp
      continuous_fst)).mul (hRc.comp ((Frame.continuous_apply
        (isCompactOperator_rankOne_apply w w')).comp continuous_snd))
  have hleft : ∀ x v' w', rankOne ℂ x (T v' w') ∈ M := fun x v' w' => by
    have hc : IsClosed {x | rankOne ℂ x (T v' w') ∈ M} := hM.preimage (by fun_prop)
    refine hc.closure_subset_iff.2 (fun x hx => ?_) (hdense x)
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨q, rfl⟩ := h; exact hone _ _ _ _
    | zero => simp
    | add x y _ _ hx hy => simpa using M.add_mem hx hy
    | smul c x _ hx => simpa using M.smul_mem c hx
  have hall : ∀ x y, rankOne ℂ x y ∈ M := fun x y => by
    have hc : IsClosed {y | rankOne ℂ x y ∈ M} := hM.preimage (by fun_prop)
    refine hc.closure_subset_iff.2 (fun y hy => ?_) (hdense y)
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨q, rfl⟩ := h; exact hleft _ _ _
    | zero => simp
    | add y z _ _ hy hz => simpa using M.add_mem hy hz
    | smul c y _ hy => simpa using M.smul_mem (starRingEnd ℂ c) hy
  exact Frame.continuous_iff_apply.2 fun K hK => mem_of_isCompactOperator hM hall hK

end FurtherNotions.TwistedPairing
