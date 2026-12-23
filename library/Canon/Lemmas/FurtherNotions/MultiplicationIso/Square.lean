/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.TensorHilbert
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Invariant
import Canon.Lemmas.Topology.AngleCocycle.Group.LineBundles
import Canon.Lemmas.Topology.AngleCocycle.Product

/-!
# The exterior square of the changes of frame

An isomorphism over the multiplication takes the changes of frame of two frames to their tensor
product, a unitary operator.

## Main results

* `FurtherNotions.MultiplicationIso.exists_square`: the tensor product of changes of frame.
-/

open Set AngleCocycle KTheory
open scoped Topology

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- **The tensor product of changes of frame.** -/
theorem exists_square (μ : MultiplicationIso τ) :
    ∃ T : unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H) →* unitary (H →L[ℂ] H),
      (∀ u v, (T (u, v) : H →L[ℂ] H) = μ.left (u : H →L[ℂ] H) * μ.right (v : H →L[ℂ] H)) ∧
      (∀ p q u v, μ.frame (τ.act p u) (τ.act q v) = τ.act (μ.frame p q) (T (u, v))) ∧
      (∀ a b, T (phase a, phase b) = phase (a + b)) ∧
      ∀ {Y : Type} [TopologicalSpace Y] {u v : Y → unitary (H →L[ℂ] H)} {s : Set Y},
        IsStrongOn u s → IsStrongOn v s → IsStrongOn (fun y => T (u y, v y)) s := by
  obtain ⟨T, hT, hp, hs⟩ := exists_tensorUnitary μ.inner_tensor μ.dense_tensor
  have hl : ∀ u, (T (u, 1) : H →L[ℂ] H) = μ.left (u : H →L[ℂ] H) := fun u =>
    μ.ext_of_tensor fun v w => by rw [hT, μ.left_tensor]; rfl
  have hr : ∀ v, (T (1, v) : H →L[ℂ] H) = μ.right (v : H →L[ℂ] H) := fun u =>
    μ.ext_of_tensor fun v w => by rw [hT, μ.right_tensor]; rfl
  have hm : ∀ u v, T (u, v) = T (u, 1) * T (1, v) := fun u v => by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  refine ⟨T, fun u v => by rw [hm, Submonoid.coe_mul, hl, hr], fun p q u v => ?_, fun a b => ?_,
    fun hu hv => hs _ _ _ hu hv⟩
  · obtain ⟨w, hw, hw'⟩ := μ.frame_act_left p (τ.act q v) u
    obtain ⟨w₁, hw₁, hw₁'⟩ := μ.frame_act_right p q v
    have e : w = T (u, 1) := Subtype.ext (hw.trans (hl u).symm)
    have e₁ : w₁ = T (1, v) := Subtype.ext (hw₁.trans (hr v).symm)
    rw [hw', hw₁', τ.act_mul, e, e₁, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  · have h := hp a b 1 1
    rwa [mul_one, mul_one, ← Prod.one_eq_mk, map_one, mul_one] at h

end FurtherNotions.MultiplicationIso
