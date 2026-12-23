/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Components
import Canon.Lemmas.Links2.SurfaceTangle.HeightOrder
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.IncreasingStates

/-!
# The height order on the ends of a tangle

The ends of a tangle given by framed curves are the ends of its arcs. The ends of a tangle given by
bands are the connected components of the set of its points over the boundary. These correspond, and
the height orders agree.

## Main results

* `Published2.Links.StatedTangle.IsBandsOf.exists_endEquiv`
-/

open Set Function Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}

/-- **The height orders agree.** Let the bands of the tangle `T` run along the framed curves of `α`.
Then the ends of the arcs of `α` correspond to the ends of `T`. An end `q` lies above an end `p` in
the sense of `Canon.Skein.Tangle.IsAbove` exactly when the end of `T` that corresponds to `q` is
above that of `p` in the sense of `Published2.SurfaceTangle.IsAbove`. -/
theorem IsBandsOf.exists_endEquiv [T2Space F] (h : IsBandsOf α T) :
    ∃ e : α.End ≃ ConnectedComponents ↥(T.1.1 ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F),
      (∀ p, ∃ hx, e p = ConnectedComponents.mk ⟨(α.endPoint p).proj, hx⟩) ∧
      ∀ p q, α.toTangle.IsAbove p q ↔ SurfaceTangle.IsAbove T (e q) (e p) := by
  obtain ⟨c, a, hp, hT, -, ha⟩ := h
  have hT' : T.1.1 = bandSystemSet c a := congrArg Prod.fst hT
  have hB : T.1.1 ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F = ⋃ e, endSegment a e := by
    ext x
    rw [hT', mem_iUnion]
    refine ⟨fun hx => hp.exists_mem_endSegment hx.1 (TangleStack.mem_boundary_prod_real_iff.2 hx.2),
      fun ⟨e, hx⟩ => ⟨(hp.endSegment_subset e hx).1,
        TangleStack.mem_boundary_prod_real_iff.1 (hp.endSegment_subset e hx).2⟩⟩
  have hmem : ∀ e : α.End, (α.endPoint e).proj ∈ endSegment a e := fun e => by
    have ht : endTime e.2 ∈ Icc (0 : ℝ) 1 := by cases e.2 <;> simp [endTime]
    refine ⟨0, by norm_num, ?_⟩
    refine Eq.trans ?_ (ha e.1 _ ht).1.symm
    cases e.2 <;> rfl
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv_connectedComponents (C := endSegment a)
    (fun i => ⟨⟨_, hmem i⟩, hp.isPreconnected_endSegment i⟩)
    (fun i => (hp.isCompact_endSegment i).isClosed)
    (fun i j hij => disjoint_left.2 fun x hi hj => hij (hp.eq_of_mem_endSegment hi hj)) hB
  have hx : ∀ p : α.End, (α.endPoint p).proj ∈ T.1.1 ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F :=
    fun p => hB ▸ mem_iUnion_of_mem p (hmem p)
  refine ⟨e, fun p => ⟨hx p, he p _ (hmem p)⟩, fun p q => ?_⟩
  rw [he p ⟨_, hx p⟩ (hmem p), he q ⟨_, hx q⟩ (hmem q), SurfaceTangle.isAbove_mk_iff,
    ← he p ⟨_, hx p⟩ (hmem p), ← he q ⟨_, hx q⟩ (hmem q)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h' => lt_irrefl _ (e.injective h' ▸ h2), ?_, h2⟩
    exact (connectedComponentIn_eq h1).subset (mem_connectedComponentIn (hx p).2)
  · rintro ⟨-, h1, h2⟩
    exact ⟨(connectedComponentIn_eq h1).subset (mem_connectedComponentIn (hx q).2), h2⟩

end Published2.Links.StatedTangle
