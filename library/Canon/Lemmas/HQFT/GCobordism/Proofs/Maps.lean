/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SameClass.Boundary
import Canon.Lemmas.HQFT.GCobordism.Basic
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurfaceMaps

/-!
# Maps on cobordisms with prescribed ends

## Main results

* `HQFT.XCobordism.exists_homotopicRel_ends`: a map on a cobordism can be changed by a homotopy
  relative to the base points so that it has given values on the ends, if these are homotopic to the
  old ones.
-/

open scoped Manifold ContDiff unitInterval
open Set Topology FurtherTheory.GraphHQFT ContinuousMap

universe u v w

noncomputable section

namespace HQFT.XCobordism

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The base points of an X-cobordism lie on the boundary. -/
theorem basepoints_subset_boundary (W : XCobordism.{u} X x n) :
    W.basepoints ⊆ (𝓡∂ (n + 1)).boundary W.W :=
  (union_subset_union (image_subset_range _ _) (image_subset_range _ _)).trans W.range_union.subset

/-- **The ends of a map can be prescribed** in their homotopy classes. -/
theorem exists_homotopicRel_ends {Y : Type w} [TopologicalSpace Y] (W : XCobordism.{0} X x n)
    {f : C(W.W, Y)} {g₀ : C(W.base₀.M, Y)} {g₁ : C(W.base₁.M, Y)}
    (h₀ : (f.comp ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩).HomotopicRel g₀ W.base₀.basepoints)
    (h₁ : (f.comp ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩).HomotopicRel g₁ W.base₁.basepoints) :
    ∃ f' : C(W.W, Y), f.HomotopicRel f' W.basepoints ∧ (∀ m, f' (W.incl₀ m) = g₀ m) ∧
      ∀ m, f' (W.incl₁ m) = g₁ m := by
  have hd := disjoint_left.1 W.disjoint_range
  obtain ⟨c₀, hc₀, hi₀, e₀⟩ := W.exists_baseCollar₀
  obtain ⟨c₁, hc₁, hi₁, e₁⟩ := W.exists_baseCollar₁
  obtain ⟨d₀, hd₀, ho₀, hk₀, z₀⟩ := exists_collar_compl
    (.of_continuous_injective_isOpenMap hc₀.contMDiff.continuous hi₀
      hc₀.isLocalHomeomorph.isOpenMap) W.isClosedEmbedding₁.isClosed_range
    fun m => e₀ m ▸ hd ⟨m, rfl⟩
  obtain ⟨d₁, hd₁, ho₁, hk₁, z₁⟩ := exists_collar_compl
    (.of_continuous_injective_isOpenMap hc₁.contMDiff.continuous hi₁
      hc₁.isLocalHomeomorph.isOpenMap) W.isClosedEmbedding₀.isClosed_range
    fun m => e₁ m ▸ fun h => hd h ⟨m, rfl⟩
  have z₀ (m) : d₀ (m, 0) = W.incl₀ m := (z₀ m).trans (e₀ m)
  have z₁ (m) : d₁ (m, 0) = W.incl₁ m := (z₁ m).trans (e₁ m)
  obtain ⟨H₀⟩ := h₀
  obtain ⟨H₁⟩ := h₁
  obtain ⟨f₀, L₀, hL₀⟩ := exists_homotopyRel_collar hd₀ ho₀ (fun m => congrArg f (z₀ m)) H₀
  have h₁ (m) : f₀ (W.incl₁ m) = f (W.incl₁ m) :=
    (L₀.fst_eq_snd (.inr fun ⟨p, _, h⟩ => hk₀ p ⟨m, h.symm⟩)).symm
  obtain ⟨f₁, L₁, hL₁⟩ := exists_homotopyRel_collar hd₁ ho₁
    (fun m => (congrArg f₀ (z₁ m)).trans (h₁ m)) H₁
  have h₀ (m) : f₁ (W.incl₀ m) = f₀ (W.incl₀ m) :=
    (L₁.fst_eq_snd (.inr fun ⟨p, _, h⟩ => hk₁ p ⟨m, h.symm⟩)).symm
  refine ⟨f₁, HomotopicRel.trans ⟨⟨L₀.toHomotopy, fun t y hy => L₀.eq_fst t ?_⟩⟩
    ⟨⟨L₁.toHomotopy, fun t y hy => L₁.eq_fst t ?_⟩⟩, fun m => (h₀ m).trans ?_, fun m => ?_⟩
  · rcases hy with ⟨m, hm, rfl⟩ | ⟨m, -, rfl⟩
    exacts [.inl ⟨m, hm, z₀ m⟩, .inr fun ⟨p, _, h⟩ => hk₀ p ⟨m, h.symm⟩]
  · rcases hy with ⟨m, -, rfl⟩ | ⟨m, hm, rfl⟩
    exacts [.inr fun ⟨p, _, h⟩ => hk₁ p ⟨m, h.symm⟩, .inl ⟨m, hm, z₁ m⟩]
  · exact (L₀.apply_one _).symm.trans ((congrArg (fun y => L₀ (1, y)) (z₀ m)).symm.trans
      ((hL₀ 1 m).trans (H₀.apply_one m)))
  · exact (L₁.apply_one _).symm.trans ((congrArg (fun y => L₁ (1, y)) (z₁ m)).symm.trans
      ((hL₁ 1 m).trans (H₁.apply_one m)))

end HQFT.XCobordism

end
