/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Embedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Embedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Restriction
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Restriction

/-!
# Graphs with cut arcs on some components

The part of a graph with cut arcs on some components, as an upright graph, is a part of it as a
graph with cut arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Restriction.part`: the part of a graph with cut arcs.
* `FurtherTheorems.GraphHQFT.CutGraph.Part.IsRestriction.embedding`: its embedding.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Restriction.isRestriction`: it is the part on these
  components.
-/

open Set Function RibbonGraphB AlgebraicTopology
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {V W : HQFT.Cobordism.{0} 2} {i : V.W → W.W}

namespace UprightGraph.Restriction

/-- An arc of the part meets a coupon where it does in the larger graph. -/
theorem arc_mem_range_iff {Γ : UprightGraph V} {Υ : UprightGraph W} (H : IsOntoComponents i)
    (A : Γ.Restriction Υ i) {r : Γ.Arc} {top : Bool} :
    A.arc r ∈ range (Υ.leg top) ↔ r ∈ range (Γ.leg top) := by
  constructor
  · rintro ⟨⟨c, k⟩, h⟩
    obtain ⟨c, rfl⟩ := A.exists_coupon c ((mapsTo_arc_iff H top ⟨c, k⟩).1 (h ▸ fun p hp =>
      ⟨_, A.arc_eq r p hp⟩))
    exact ⟨⟨c, k.cast (A.size_eq c).symm⟩, A.injective_arc H ((A.leg_eq top c _).symm.trans h)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, A.leg_eq top a.1 a.2⟩

variable {Γ : UprightGraph V} {Δ : CutGraph W} (A : Γ.Restriction Δ.toUpright i)

/-- The place on a base of a coupon in the larger graph. -/
def slot (a : Γ.NumberedSlot) : Δ.Arc :=
  ⟨A.coupon (Γ.couponEquiv a.1), a.2.cast (A.size_eq _)⟩

theorem legStrand_slot (top : Bool) (a : Γ.NumberedSlot) :
    Δ.legStrand top (A.slot a) = A.arc (Γ.slotArc top a) :=
  A.leg_eq top _ a.2

theorem slot_of_notMem {a : Γ.NumberedSlot} (ha : a ∉ Γ.cut) :
    A.slot a ∉ Δ.cut ∧ Δ.perm (A.slot a) = A.slot (Γ.perm a) := by
  have h : Δ.legStrand true (A.slot (Γ.perm a)) = Δ.legStrand false (A.slot a) :=
    (A.legStrand_slot _ _).trans ((congrArg A.arc (Γ.halfArc_eq ha true false)).trans
      (A.legStrand_slot _ _).symm)
  have h₁ : Δ.perm.symm (A.slot (Γ.perm a)) = A.slot a := by
    rw [← cond_true (Δ.perm.symm _) (A.slot (Γ.perm a)), ← Δ.legStrand_fst, h, Δ.legStrand_fst]
    rfl
  refine ⟨fun hc => ?_, (Equiv.symm_apply_eq _).1 h₁ |>.symm⟩
  have h₂ := congrArg (fun r : Δ.Strand => r.1.2) h
  rw [CutGraph.legStrand, cond_true, h₁] at h₂
  simp [CutGraph.legStrand, CutGraph.strand, hc] at h₂

/-- **The part of a graph with cut arcs.** -/
def part : Γ.toCut.Part Δ where
  coupon c := A.coupon (Γ.couponEquiv c)
  size_eq _ := A.size_eq _
  notMem_cut _ ha := (A.slot_of_notMem ha).1
  perm_eq _ ha := (A.slot_of_notMem ha).2

/-- The strand with a half of an arc. -/
theorem strand_arc (a : Γ.toCut.Arc) (e : Bool) :
    Δ.strand (A.part.arc a e) e = A.arc (Γ.halfArc a e) := by
  rw [← Δ.legStrand_foot, A.part.foot_arc]
  refine (A.legStrand_slot e _).trans (congrArg A.arc ?_)
  cases e <;> rfl

theorem strand_part (r : Γ.toCut.Strand) : A.part.strand r = A.arc (Γ.strandArc r) :=
  A.strand_arc _ _

/-- **It is the part on these components.** -/
theorem isRestriction (H : IsOntoComponents i) : A.part.IsRestriction i where
  isOpenEmbedding := .of_continuous_injective_isOpenMap
    H.isLocalDiffeomorph.contMDiff.continuous H.injective H.isLocalDiffeomorph.isOpenMap
  coupon_eq c p hp := (A.coupon_eq _ p hp).symm
  arc_eq a e p hp := by
    rw [← Δ.thick_strand, A.strand_arc]
    exact (A.arc_eq _ p hp).symm
  mem_cut a ha e := by
    by_contra h
    have h₁ : A.arc (Γ.halfArc a e) ∈ range (Δ.toUpright.leg !e) := by
      rw [← A.strand_arc]
      exact Δ.exists_legStrand_iff.2 fun h' => (h (by rwa [Δ.strand_fst] at h')).elim
    exact (Γ.halfArc_mem_range_iff a e e).1 ((A.arc_mem_range_iff H).1 h₁) ha rfl
  exists_coupon c p hp h := by
    obtain ⟨c, rfl⟩ := A.exists_coupon c (H.mapsTo_box (Δ.toUpright.continuousOn_coupon c) hp h)
    exact ⟨Γ.couponEquiv.symm c, congrArg A.coupon (Γ.couponEquiv.apply_symm_apply c)⟩

end UprightGraph.Restriction

/-- **The embedding of a part on some components.** -/
def CutGraph.Part.IsRestriction.embedding {Γ : CutGraph V} {Δ : CutGraph W} {F : Γ.Part Δ}
    (h : F.IsRestriction i) (H : IsOntoComponents i) : Γ.Embedding Δ where
  toPart := F
  map := ⟨i, h.isOpenEmbedding.continuous⟩
  injective_map := h.injective
  isLocalCycleAt v hv c hc := by
    exact hc.push finrank_euclideanSpace_fin ⟨i, h.isOpenEmbedding.continuous⟩ hv
      (((H.isLocalDiffeomorph v).isInteriorPoint_iff (by simp)).1 hv)
      ((H.isLocalDiffeomorph v).mdifferentiableAt (by simp))
      ((V.orientation.preservesAt_toOrientation_iff W.orientation v).2 (H.isPreserving v))
      fun y hy => h.injective hy
  map_coupon c p hp := (h.coupon_eq c p hp).symm
  exists_map_arc a e p hp := ⟨p.2.1, hp.2.1, (h.arc_eq a e p hp).symm⟩
  map_tile a e _ s hs z hz := (h.arc_eq a e (s, level e, z)
    ⟨hs, FurtherTheory.GraphHQFT.RibbonGraph.level_mem e, hz⟩).symm

end FurtherTheorems.GraphHQFT

end
