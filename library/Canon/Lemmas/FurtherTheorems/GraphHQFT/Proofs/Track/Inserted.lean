/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Graph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.CutExists

/-!
# A coupon inserted in an arc

## Main results

* `FurtherTheorems.GraphHQFT.UprightCobordism.exists_inserted`: an upright graph is refined by a graph
  with cut arcs with one more coupon, which lies on a given arc and can be erased.
-/

open Set CategoryTheory TensorCat RibbonGraphB

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  (P : UprightCobordism M N)

/-- **A coupon is inserted in an arc** that is attached at both ends. -/
theorem exists_inserted (hP : P.graph.IsTied) {r : P.graph.Arc}
    (hr : ∀ top, r ∈ range (P.graph.leg top)) : ∃ (D : P.Cutting) (c : Fin D.graph.coupons),
      range D.refines.coupon = {c}ᶜ ∧ (∀ e, D.graph.IsErasable c e) ∧
        ∀ t, D.refines.arc t = r ↔ ∃ e, D.graph.legStrand e (D.graph.first c) = t := by
  obtain ⟨B, hB⟩ := P.graph.exists_beads {(r, true)}
  have hT : B.graph.IsTied := B.isTied fun r => .inl (hP r)
  have hB' : ∀ j : B.tips, j.1 = (r, true) := fun j => hB.subset j.2
  let i : B.tips := ⟨(r, true), hB ▸ rfl⟩
  let c : Fin B.graph.toCut.coupons := B.graph.couponEquiv.symm (.inr i)
  have hc : B.graph.couponEquiv c = .inr i := B.graph.couponEquiv.apply_symm_apply _
  have hs : ∀ e, B.graph.slotArc e (B.graph.toCut.first c) = B.side i e := fun e => by
    have key : ∀ (d : B.Coupon) (_ : d = .inr i) j, B.leg e ⟨d, j⟩ = B.side i e := by
      rintro _ rfl j
      rfl
    exact key _ hc _
  have hh : ∀ e, B.graph.halfArc (cond e (B.graph.toCut.above c) (B.graph.toCut.first c)) e =
      B.side i e := fun e => by
    rw [← hs]
    cases e
    exacts [rfl, congrArg (B.graph.slotArc true) (B.graph.toCut.perm_above c)]
  have hcut : ∀ e, cond e (B.graph.toCut.above c) (B.graph.toCut.first c) ∉ B.graph.cut :=
    fun e ha => (B.graph.halfArc_mem_range_iff _ e e).1 (hh e ▸
      B.mem_range_leg.2 (.inl (B.base_side i e ▸ hr !e))) ha rfl
  refine ⟨.ofTied hT B.refinement fun r e hr q _ => B.arc_level hr q, c, ?_,
    fun e => ⟨?_, fun h => ?_, hcut e⟩, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · ext d
    obtain ⟨d | j, rfl⟩ := B.graph.couponEquiv.symm.surjective d
    · exact iff_of_true ⟨d, rfl⟩ fun h => Sum.inl_ne_inr (B.graph.couponEquiv.symm.injective h)
    · refine iff_of_false (fun ⟨d, h⟩ => Sum.inl_ne_inr (B.graph.couponEquiv.symm.injective h))
        (not_not.2 ?_)
      exact congrArg (B.graph.couponEquiv.symm ∘ Sum.inr) (Subtype.ext (hB' j))
  · exact congrArg B.size hc
  · have h₁ := (congrArg (B.graph.halfArc · true) h).symm.trans (hh true)
    have := (h₁.symm.trans (B.graph.halfArc_eq (hcut false) _ _)).trans (hh false)
    simp [UprightGraph.Beads.side, i] at this
  · obtain ⟨e, h⟩ | ⟨j, -, h⟩ := B.side_or (i := i) ht
    · exact ⟨e, hT.bijective_strandArc.1 ((B.graph.strandArc_legStrand e _).trans ((hs e).trans h))⟩
    · simp [hB' j, i] at h
  · rintro ⟨e, rfl⟩
    exact (congrArg B.base ((B.graph.strandArc_legStrand e _).trans (hs e))).trans (B.base_side i e)

end FurtherTheorems.GraphHQFT.UprightCobordism

end
