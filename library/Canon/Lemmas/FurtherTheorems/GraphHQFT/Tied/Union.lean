/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Pieces

/-!
# Disjoint unions of coloured cobordisms without coupons that carry no arcs

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.DisjointUnion.nonempty_tied`: the reduced cobordism of
  a disjoint union is a disjoint union.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.DisjointUnion

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {T : PointedEilenbergMacLaneOne G X x}
  {L M L' M' L'' M'' : ColouredSurface S T.fundamentalGroupEquiv} {D₀ : L.DisjointUnion L' L''}
  {D₁ : M.DisjointUnion M' M''} {P : ColouredCobordism L M} {P' : ColouredCobordism L' M'}
  {Q : ColouredCobordism L'' M''}

/-- **Disjoint unions without the coupons that carry no arcs.** -/
theorem nonempty_tied (D : DisjointUnion D₀ D₁ P P' Q) :
    Nonempty (DisjointUnion D₀ D₁ P.tied P'.tied Q.tied) := by
  have hi := D.isLocalDiffeomorph_i.contMDiff
  have hj := D.isLocalDiffeomorph_j.contMDiff
  have hd s := D.isCompl_range.disjoint.mono_left (image_subset_range D.i s)
  have hd' s := D.isCompl_range.disjoint.symm.mono_left (image_subset_range D.j s)
  have hc : ∀ c, c ∈ range D.part₀.coupon ∨ c ∈ range D.part₁.coupon := fun c => by
    obtain ⟨c | c, rfl⟩ := D.bijective_coupon.2 c
    exacts [.inl ⟨c, rfl⟩, .inr ⟨c, rfl⟩]
  have ha : ∀ r, r ∈ range D.part₀.arc ∨ r ∈ range D.part₁.arc := fun r => by
    obtain ⟨r | r, rfl⟩ := D.bijective_arc.2 r
    exacts [.inl ⟨r, rfl⟩, .inr ⟨r, rfl⟩]
  obtain ⟨h, g, g', H, K, K', hm, hm', -⟩ := D.part₀.isPart.exists_extends T D.part₁.isPart
    (hi.continuous.isClosedEmbedding D.injective_i) (hj.continuous.isClosedEmbedding D.injective_j)
      (hd _) (hd' _) fun c _ => hc c
  exact ⟨{
    toManifoldUnion := D.toManifoldUnion
    unionMap := h
    part₀ := D.part₀.tied K H hm
    part₁ := D.part₁.tied K' H hm'
    bijective_arc := D.bijective_arc
    bijective_coupon := Q.graph.bijective_tied D.bijective_coupon
      (e := Sum.map (fun c => P.graph.tied c) fun c => P'.graph.tied c)
      ((Subtype.val_injective.comp P.graph.tied.injective).sumMap
        (Subtype.val_injective.comp P'.graph.tied.injective))
      (by
        rintro (c | c) hc
        · obtain ⟨c, rfl⟩ := D.part₀.isPart.exists_tied_eq hc
          exact ⟨.inl c, rfl⟩
        · obtain ⟨c, rfl⟩ := D.part₁.isPart.exists_tied_eq hc
          exact ⟨.inr c, rfl⟩)
      (by
        rintro (c | c)
        exacts [D.part₀.tied_tiedCoupon c, D.part₁.tied_tiedCoupon c])
    points_eq := (D.part₀.isPart.tiedPoints_eq D.part₁.isPart hi hj D.injective_i D.injective_j
      D.isPreserving_i D.isPreserving_j (hd _) (hd' _) ha
        (D.points_eq.trans (union_empty _).symm)).trans
          (union_eq_left.2 fun _ h => (notMem_empty _ h.1).elim)
    source_i := D.source_i.tied K H hm
    source_j := D.source_j.tied K' H hm'
    target_i := D.target_i.tied K H hm
    target_j := D.target_j.tied K' H hm' }⟩

end FurtherTheory.GraphHQFT.ColouredCobordism.DisjointUnion
