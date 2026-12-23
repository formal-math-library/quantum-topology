/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlgebraBundles.RankOne
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Representations of a tensor product of algebras of compact operators

Let `H₁`, `H₂` and `H` be Hilbert spaces.  An isomorphism of the tensor product of the algebras
`K(H₁)` and `K(H₂)` with `K(H)` is `A ⊗ B ↦ A ⊗ B` for an identification of `H` with the Hilbert
tensor product of `H₁` and `H₂`.

## Main results

* `KTheory.exists_tensor_of_compactOperators`: the identification.
-/

noncomputable section

open Checks.CompactQuantumGroup Set

namespace KTheory

variable {H₁ H₂ H : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Φ : compactOperators H₁ →ₗ[ℂ] compactOperators H₂ →ₗ[ℂ] compactOperators H}
  (hm : ∀ a a' b b', Φ (a * a') (b * b') = Φ a b * Φ a' b')
  (hs : ∀ a b, Φ (star a) (star b) = star (Φ a b))
  (hc : Continuous fun q : compactOperators H₁ × compactOperators H₂ => Φ q.1 q.2)
  (hd : (Submodule.span ℂ (range fun q : compactOperators H₁ × compactOperators H₂ =>
    Φ q.1 q.2)).topologicalClosure = ⊤)

include hm hc hd in
/-- The image of a pair of projections to unit vectors is not zero. -/
private theorem apply_compactRankOne_ne_zero [Nontrivial H] {e₁ : H₁} {e₂ : H₂}
    (he₁ : inner ℂ e₁ e₁ = 1) (he₂ : inner ℂ e₂ e₂ = 1) :
    Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) ≠ 0 := fun h => by
  have h₁ : ∀ x y z w, Φ (compactRankOne x y) (compactRankOne z w) = 0 := fun x y z w => by
    have h₂ : compactRankOne x y =
        compactRankOne x e₁ * (compactRankOne e₁ e₁ * compactRankOne e₁ y) := by
      rw [compactRankOne_mul, he₁, one_smul, compactRankOne_mul, he₁, one_smul]
    have h₃ : compactRankOne z w =
        compactRankOne z e₂ * (compactRankOne e₂ e₂ * compactRankOne e₂ w) := by
      rw [compactRankOne_mul, he₂, one_smul, compactRankOne_mul, he₂, one_smul]
    rw [h₂, h₃, hm, hm, h, zero_mul, mul_zero]
  have h₂ : ∀ a z w, Φ a (compactRankOne z w) = 0 := fun a z w => by
    have hcl : IsClosed {a | Φ a (compactRankOne z w) = 0} :=
      isClosed_eq (hc.comp (continuous_id.prodMk continuous_const)) continuous_const
    exact (eq_top_of_compactRankOne_mem (M := LinearMap.ker (Φ.flip (compactRankOne z w))) hcl
      fun x y => h₁ x y z w).ge (Submodule.mem_top (x := a))
  have h₃ : ∀ a b, Φ a b = 0 := fun a b => by
    have hcl : IsClosed {b | Φ a b = 0} :=
      isClosed_eq (hc.comp (continuous_const.prodMk continuous_id)) continuous_const
    exact (eq_top_of_compactRankOne_mem (M := LinearMap.ker (Φ a)) hcl
      fun z w => h₂ a z w).ge (Submodule.mem_top (x := b))
  obtain ⟨x, hx⟩ := exists_inner_self_eq_one H
  have h₄ : compactRankOne x x ∈ (⊥ : Submodule ℂ (compactOperators H)).topologicalClosure := by
    have h₅ : Submodule.span ℂ (range fun q : compactOperators H₁ × compactOperators H₂ =>
        Φ q.1 q.2) = ⊥ := Submodule.span_eq_bot.2 (forall_mem_range.2 fun q => h₃ _ _)
    rw [← h₅, hd]
    exact Submodule.mem_top
  have h₅ : compactRankOne x x = 0 :=
    (isClosed_singleton (x := (0 : compactOperators H))).closure_subset h₄
  have h₆ : inner ℂ x x • x = 0 := (compactRankOne_apply x x x).symm.trans
    (congrArg (fun K : compactOperators H => (K : H →L[ℂ] H) x) h₅)
  rw [hx, one_smul] at h₆
  rw [h₆, inner_zero_left] at hx
  exact zero_ne_one hx

include hm hc hd in
/-- The image of a pair of projections to unit vectors fixes a unit vector. -/
private theorem exists_fixed [Nontrivial H] {e₁ : H₁} {e₂ : H₂} (he₁ : inner ℂ e₁ e₁ = 1)
    (he₂ : inner ℂ e₂ e₂ = 1) : ∃ f : H,
      (Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) : H →L[ℂ] H) f = f ∧ inner ℂ f f = 1 := by
  have hqq : Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) *
      Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) =
        Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) := by
    rw [← hm, compactRankOne_mul, he₁, one_smul, compactRankOne_mul, he₂, one_smul]
  obtain ⟨v, hv⟩ : ∃ v, (Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) : H →L[ℂ] H) v ≠ 0 := by
    by_contra! h
    exact apply_compactRankOne_ne_zero hm hc hd he₁ he₂ (Subtype.ext (ContinuousLinearMap.ext h))
  refine ⟨((‖(Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) : H →L[ℂ] H) v‖⁻¹ : ℝ) : ℂ) •
    (Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) : H →L[ℂ] H) v, ?_,
      inner_self_inv_norm_smul hv⟩
  rw [map_smul]
  exact congrArg _ (congrArg (fun K : compactOperators H => (K : H →L[ℂ] H) v) hqq)

include hd in
/-- A closed subspace with the images of a unit vector under operators with dense span is the whole
space. -/
private theorem eq_top_of_apply_mem {S : Submodule ℂ H} (hS : IsClosed (S : Set H)) {f : H}
    (hf : inner ℂ f f = 1) (h : ∀ a b, (Φ a b : H →L[ℂ] H) f ∈ S) : S = ⊤ := by
  have hcl : IsClosed {K : compactOperators H | (K : H →L[ℂ] H) f ∈ S} :=
    hS.preimage ((continuous_eval_const f).comp continuous_subtype_val)
  let M : Submodule ℂ (compactOperators H) :=
    { carrier := {K | (K : H →L[ℂ] H) f ∈ S}
      add_mem' := fun {K K'} h h' => S.add_mem h h'
      zero_mem' := S.zero_mem
      smul_mem' := fun c K h => S.smul_mem c h }
  have hM : M = ⊤ := top_le_iff.1 (hd.ge.trans (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (forall_mem_range.2 fun q => h q.1 q.2)) hcl))
  refine eq_top_iff.2 fun x _ => ?_
  have h : compactRankOne x f ∈ M := hM ▸ Submodule.mem_top
  have h' : (compactRankOne x f : H →L[ℂ] H) f ∈ S := h
  rwa [compactRankOne_apply, hf, one_smul] at h'

include hm hs hc hd in
/-- **The isomorphisms of `K(H₁) ⊗ K(H₂)` with `K(H)`**: a continuous bilinear map that is
multiplicative, compatible with the involutions and has dense span is `(A, B) ↦ A ⊗ B` for an
identification of `H` with the tensor product of `H₁` and `H₂`. -/
theorem exists_tensor_of_compactOperators [Nontrivial H₁] [Nontrivial H₂] [Nontrivial H] :
    ∃ T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H,
      (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤ ∧
      ∀ a b v w, (Φ a b : H →L[ℂ] H) (T v w) = T ((a : H₁ →L[ℂ] H₁) v) ((b : H₂ →L[ℂ] H₂) w) := by
  obtain ⟨e₁, he₁⟩ := exists_inner_self_eq_one H₁
  obtain ⟨e₂, he₂⟩ := exists_inner_self_eq_one H₂
  obtain ⟨f, hf, hff⟩ := exists_fixed hm hc hd he₁ he₂
  -- the tensors are the images of the fixed vector
  let T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H := LinearMap.mk₂ ℂ
    (fun x y => (Φ (compactRankOne x e₁) (compactRankOne y e₂) : H →L[ℂ] H) f)
    (fun x x' y => by rw [compactRankOne_add, map_add]; rfl)
    (fun c x y => by rw [compactRankOne_smul, map_smul]; rfl)
    (fun x y y' => by rw [compactRankOne_add, map_add]; rfl)
    (fun c x y => by rw [compactRankOne_smul, map_smul]; rfl)
  have hT : ∀ x y, T x y = (Φ (compactRankOne x e₁) (compactRankOne y e₂) : H →L[ℂ] H) f :=
    fun _ _ => rfl
  clear_value T
  have hmul : ∀ a b x y, (Φ a b : H →L[ℂ] H) (T x y) =
      T ((a : H₁ →L[ℂ] H₁) x) ((b : H₂ →L[ℂ] H₂) y) := fun a b x y => by
    have h := hm a (compactRankOne x e₁) b (compactRankOne y e₂)
    rw [mul_compactRankOne, mul_compactRankOne] at h
    rw [hT, hT, h]
    rfl
  refine ⟨T, fun x x' y y' => ?_, ?_, hmul⟩
  · have h : star (Φ (compactRankOne x e₁) (compactRankOne y e₂)) *
        Φ (compactRankOne x' e₁) (compactRankOne y' e₂) =
          (inner ℂ x x' * inner ℂ y y') • Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) := by
      rw [← hs, ← hm, star_compactRankOne, star_compactRankOne, compactRankOne_mul,
        compactRankOne_mul, map_smul, LinearMap.map_smul₂, smul_smul, mul_comm]
    have h' : star (Φ (compactRankOne x e₁) (compactRankOne y e₂) : H →L[ℂ] H)
        ((Φ (compactRankOne x' e₁) (compactRankOne y' e₂) : H →L[ℂ] H) f) =
          (inner ℂ x x' * inner ℂ y y') •
            (Φ (compactRankOne e₁ e₁) (compactRankOne e₂ e₂) : H →L[ℂ] H) f :=
      congrArg (fun K : compactOperators H => (K : H →L[ℂ] H) f) h
    rw [hT, hT, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      h', hf, inner_smul_right, hff, mul_one]
  · refine eq_top_of_apply_mem hd (Submodule.isClosed_topologicalClosure _) hff fun a b => ?_
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨((a : H₁ →L[ℂ] H₁) e₁, (b : H₂ →L[ℂ] H₂) e₂), ?_⟩)
    exact (hmul a b e₁ e₂).symm.trans (by rw [hT, hf])

end KTheory

end
