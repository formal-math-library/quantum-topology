/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.CompactQuantumGroup.CompactOperators

/-!
# Operators of rank one in the algebra of compact operators

The operators `z ↦ ⟨y, z⟩ x` of rank one span a dense subspace of the algebra `K(H)` of the compact
operators of a Hilbert space.

## Main definitions

* `KTheory.compactRankOne`: the operator of rank one of two vectors.

## Main results

* `KTheory.eq_top_of_compactRankOne_mem`: a closed subspace with all of them is the whole algebra.
-/

noncomputable section

open Checks.CompactQuantumGroup CStarMinTensor InnerProductSpace QuantumCorep

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A vector that is not zero, divided by its norm, is a unit vector. -/
theorem inner_self_inv_norm_smul {v : H} (hv : v ≠ 0) :
    inner ℂ (((‖v‖⁻¹ : ℝ) : ℂ) • v) (((‖v‖⁻¹ : ℝ) : ℂ) • v) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  norm_num

variable (H) in
/-- A Hilbert space that is not zero has a unit vector. -/
theorem exists_inner_self_eq_one [Nontrivial H] : ∃ e : H, inner ℂ e e = 1 :=
  (exists_ne (0 : H)).imp' _ fun _ => inner_self_inv_norm_smul

variable [CompleteSpace H]

/-- The operator `z ↦ ⟨y, z⟩ x` of rank one, as an element of the algebra of compact operators. -/
def compactRankOne (x y : H) : compactOperators H :=
  ⟨rankOne ℂ x y, isCompactOperator_rankOne x y⟩

/-- The values of an operator of rank one. -/
theorem compactRankOne_apply (x y z : H) :
    (compactRankOne x y : H →L[ℂ] H) z = (inner ℂ y z : ℂ) • x :=
  rankOne_apply x y z

/-- An operator after one of rank one. -/
theorem mul_compactRankOne (K : compactOperators H) (x y : H) :
    K * compactRankOne x y = compactRankOne ((K : H →L[ℂ] H) x) y :=
  Subtype.ext (comp_rankOne x y (K : H →L[ℂ] H))

/-- The adjoint of an operator of rank one. -/
theorem star_compactRankOne (x y : H) : star (compactRankOne x y) = compactRankOne y x :=
  Subtype.ext (star_rankOne H x y)

/-- The operator of rank one is additive in the first vector. -/
theorem compactRankOne_add (x x' y : H) :
    compactRankOne (x + x') y = compactRankOne x y + compactRankOne x' y :=
  Subtype.ext (by simp [compactRankOne])

/-- The operator of rank one is linear in the first vector. -/
theorem compactRankOne_smul (c : ℂ) (x y : H) :
    compactRankOne (c • x) y = c • compactRankOne x y :=
  Subtype.ext (by simp [compactRankOne])

/-- The product of two operators of rank one. -/
theorem compactRankOne_mul (x y z w : H) :
    compactRankOne x y * compactRankOne z w = (inner ℂ y z : ℂ) • compactRankOne x w := by
  rw [mul_compactRankOne, compactRankOne_apply, compactRankOne_smul]

/-- **A closed subspace with all operators of rank one is the algebra of compact operators.** -/
theorem eq_top_of_compactRankOne_mem {M : Submodule ℂ (compactOperators H)}
    (hM : IsClosed (M : Set (compactOperators H))) (h : ∀ x y, compactRankOne x y ∈ M) : M = ⊤ := by
  refine eq_top_iff.2 fun K _ => ?_
  refine hM.closure_subset (closure_subtype.2 (closure_mono ?_ (mem_closure_span_rankOne K.2)))
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hz
    exact ⟨compactRankOne x y, h x y, rfl⟩
  | zero => exact ⟨0, M.zero_mem, rfl⟩
  | add z w _ _ hz hw =>
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, hb, rfl⟩ := hw
    exact ⟨a + b, M.add_mem ha hb, rfl⟩
  | smul c z _ hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨c • a, M.smul_mem c ha, rfl⟩

/-- A closed subspace of the compact operators with all operators of rank one of vectors from a set
with dense span is the whole algebra. -/
theorem eq_top_of_compactRankOne_mem_of_dense {S : Set H}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤) {M : Submodule ℂ (compactOperators H)}
    (hM : IsClosed (M : Set (compactOperators H)))
    (h : ∀ x ∈ S, ∀ y ∈ S, compactRankOne x y ∈ M) : M = ⊤ := by
  have hd : Dense (Submodule.span ℂ S : Set H) := Submodule.dense_iff_topologicalClosure_eq_top.2 hS
  have hx : ∀ y, Continuous fun x => compactRankOne x y := fun y =>
    (((rankOne ℂ (E := H) (F := H)).flip y).continuous).subtype_mk _
  have hy : ∀ x, Continuous fun y => compactRankOne x y := fun x =>
    ((rankOne ℂ (E := H) (F := H) x).continuous).subtype_mk _
  have h₁ : ∀ y ∈ S, ∀ x, compactRankOne x y ∈ M := fun y hyS x => by
    refine hd.induction (P := fun x => compactRankOne x y ∈ M) (fun x hxS => ?_)
      (hM.preimage (hx y)) x
    induction hxS using Submodule.span_induction with
    | mem x hxS => exact h x hxS y hyS
    | zero => exact (congrArg (· ∈ M) (Subtype.ext (by simp [compactRankOne]))).mpr M.zero_mem
    | add x x' _ _ hx hx' => exact compactRankOne_add x x' y ▸ M.add_mem hx hx'
    | smul c x _ hx => exact compactRankOne_smul c x y ▸ M.smul_mem c hx
  refine eq_top_of_compactRankOne_mem hM fun x y => ?_
  refine hd.induction (P := fun y => compactRankOne x y ∈ M) (fun y hyS => ?_)
    (hM.preimage (hy x)) y
  induction hyS using Submodule.span_induction with
  | mem y hyS => exact h₁ y hyS x
  | zero => exact (congrArg (· ∈ M) (Subtype.ext (by simp [compactRankOne]))).mpr M.zero_mem
  | add y y' _ _ hy hy' =>
    exact (congrArg (· ∈ M) (Subtype.ext (by simp [compactRankOne]))).mpr (M.add_mem hy hy')
  | smul c y _ hy =>
    exact (congrArg (· ∈ M) (Subtype.ext (by simp [compactRankOne]))).mpr
      (M.smul_mem (starRingEnd ℂ c) hy)

end KTheory

end
