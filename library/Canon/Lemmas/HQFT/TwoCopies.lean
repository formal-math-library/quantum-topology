/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.CircleModels
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.Topology.SumComponentMem

/-!
# Two copies of an X-manifold

Two copies of an X-manifold can be exchanged.  The exchange does not extend to a map of the cylinder
that is the identity at the bottom.

## Main definitions

* `HQFT.XManifold.double M`: two copies of the X-manifold `M`.
* `HQFT.XManifold.exchange M`: the X-homeomorphism that exchanges them.
-/

open scoped Manifold ContDiff
open Set

universe v

noncomputable section

namespace HQFT.XManifold

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} (M : XManifold.{0} X x n)

/-- Two copies of an X-manifold. -/
def double : XManifold.{0} X x n where
  M := M.M ⊕ M.M
  orientation := M.orientation.sum M.orientation
  basepoints := Sum.inl '' M.basepoints ∪ Sum.inr '' M.basepoints
  existsUnique_basepoint := by
    rintro (a | a) <;> obtain ⟨p, ⟨hp, hc⟩, hu⟩ := M.existsUnique_basepoint a
    · refine ⟨.inl p, ⟨.inl ⟨p, hp, rfl⟩, inl_mem_connectedComponent_inl_iff.2 hc⟩, ?_⟩
      rintro _ ⟨⟨q, hq, rfl⟩ | ⟨q, -, rfl⟩, hc'⟩
      · exact congrArg Sum.inl (hu q ⟨hq, inl_mem_connectedComponent_inl_iff.1 hc'⟩)
      · exact absurd hc' inr_notMem_connectedComponent_inl
    · refine ⟨.inr p, ⟨.inr ⟨p, hp, rfl⟩, inr_mem_connectedComponent_inr_iff.2 hc⟩, ?_⟩
      rintro _ ⟨⟨q, -, rfl⟩ | ⟨q, hq, rfl⟩, hc'⟩
      · exact absurd hc' inl_notMem_connectedComponent_inr
      · exact congrArg Sum.inr (hu q ⟨hq, inr_mem_connectedComponent_inr_iff.1 hc'⟩)
  charMap := ⟨Sum.elim M.charMap M.charMap, M.charMap.continuous.sumElim M.charMap.continuous⟩
  charMap_basepoint := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> exact M.charMap_basepoint p hp

/-- The exchange of the two copies. -/
def exchange : M.double.XHomeomorph M.double where
  toDiffeomorph := .sumComm (𝓡 n) M.M ∞ M.M
  isPreserving := M.orientation.isPreserving_swap M.orientation
  image_basepoints := by
    change Sum.swap '' (Sum.inl '' M.basepoints ∪ Sum.inr '' M.basepoints) = _
    rw [image_union, image_image, image_image, union_comm]
    rfl
  charMap_comp := by rintro (m | m) <;> rfl

/-- No continuous map of the cylinder over two copies is the identity at the bottom and exchanges
them at the top. -/
theorem not_exchange {f : M.double.cylinderCobordism.W → M.double.cylinderCobordism.W}
    (hf : Continuous f) (m : M.M) (h₀ : f (M.double.slice ⊥ (.inl m)) = M.double.slice ⊥ (.inl m)) :
    f (M.double.slice ⊤ (.inl m)) ≠ M.double.slice ⊤ (.inr m) := fun h₁ => by
  let f' : Icc (0 : ℝ) 1 × (M.M ⊕ M.M) → Icc (0 : ℝ) 1 × (M.M ⊕ M.M) := f
  have hc : Continuous fun t => Sum.isLeft (f' (t, .inl m)).2 :=
    continuous_isLeft.comp (continuous_snd.comp (Continuous.comp (g := f') hf (by fun_prop)))
  have h := PreconnectedSpace.constant inferInstance hc (x := ⊥) (y := ⊤)
  rw [show f' (⊥, .inl m) = (⊥, .inl m) from h₀, show f' (⊤, .inl m) = (⊤, .inr m) from h₁] at h
  exact Bool.noConfusion (h : true = false)

end HQFT.XManifold
