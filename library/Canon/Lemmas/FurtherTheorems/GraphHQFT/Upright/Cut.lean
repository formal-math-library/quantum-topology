/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Graph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Upright graphs as graphs with cut arcs

An upright graph each of whose arcs meets a coupon is an upright graph with cut arcs.  Its arcs from
a coupon to the boundary and from the boundary to a coupon are as many, and they are put together in
pairs to the cut arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.IsTied`: upright graphs of this kind.
* `FurtherTheorems.GraphHQFT.UprightGraph.toCut`: the graph with cut arcs.
* `FurtherTheorems.GraphHQFT.UprightGraph.strandArc`: the arc that contains a strand.
* `FurtherTheorems.GraphHQFT.UprightGraph.IsTied.refinement`: both are the same graph.
-/

open Set RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} (Γ : UprightGraph W)

/-- Each arc meets a coupon. -/
def IsTied : Prop :=
  ∀ r, ∃ top, r ∈ range (Γ.leg top)

theorem _root_.FurtherTheorems.GraphHQFT.CutGraph.isTied_toUpright (Γ : CutGraph W) :
    Γ.toUpright.IsTied := fun r =>
  ⟨!(!r.1.2), Γ.exists_legStrand_iff.2 fun _ => (Bool.not_ne_self _).symm⟩

/-- The coupons, numbered. -/
def couponEquiv : Fin (Nat.card Γ.Coupon) ≃ Γ.Coupon :=
  (Finite.equivFin _).symm

/-- The places on the bases of the numbered coupons. -/
abbrev NumberedSlot : Type :=
  (c : Fin (Nat.card Γ.Coupon)) × Fin (Γ.size (Γ.couponEquiv c))

/-- The arc at a place on the bottom (`false`) or the top of a numbered coupon. -/
def slotArc (top : Bool) (a : Γ.NumberedSlot) : Γ.Arc :=
  Γ.leg top ⟨Γ.couponEquiv a.1, a.2⟩

theorem injective_slotArc (top : Bool) : (Γ.slotArc top).Injective := fun a b h => by
  obtain ⟨c, i⟩ := a
  obtain ⟨d, j⟩ := b
  have h := Γ.injective_leg top h
  obtain rfl : c = d := Γ.couponEquiv.injective (congrArg Sigma.fst h)
  simpa using h

theorem range_slotArc (top : Bool) : range (Γ.slotArc top) = range (Γ.leg top) := by
  refine Subset.antisymm (range_subset_iff.2 fun a => ⟨_, rfl⟩) ?_
  rintro _ ⟨⟨c, i⟩, rfl⟩
  obtain ⟨c, rfl⟩ := Γ.couponEquiv.surjective c
  exact ⟨⟨c, i⟩, rfl⟩

/-- The permutation that leads from the start of an arc to its end. -/
def perm : Equiv.Perm Γ.NumberedSlot :=
  (exists_perm_of_injective (Γ.injective_slotArc false) (Γ.injective_slotArc true)).choose

theorem perm_eq {a b : Γ.NumberedSlot} (hab : Γ.slotArc true b = Γ.slotArc false a) :
    Γ.perm a = b :=
  (exists_perm_of_injective (Γ.injective_slotArc false) (Γ.injective_slotArc true)).choose_spec
    a b hab

/-- The arc that starts at a place on a bottom base, or the arc that ends at the place on a top base
which the permutation assigns to it. -/
def halfArc (a : Γ.NumberedSlot) (e : Bool) : Γ.Arc :=
  cond e (Γ.slotArc true (Γ.perm a)) (Γ.slotArc false a)

/-- The places where these are two arcs. -/
def cut : Set Γ.NumberedSlot :=
  {a | Γ.halfArc a true ≠ Γ.halfArc a false}

theorem eq_of_halfArc_eq {a a' : Γ.NumberedSlot} {e e' : Bool}
    (H : Γ.halfArc a e = Γ.halfArc a' e') : a = a' := by
  cases e <;> cases e'
  · exact Γ.injective_slotArc false H
  · exact Γ.perm.injective (Γ.perm_eq H.symm)
  · exact Γ.perm.injective (Γ.perm_eq H).symm
  · exact Γ.perm.injective (Γ.injective_slotArc true H)

theorem halfArc_eq {a : Γ.NumberedSlot} (ha : a ∉ Γ.cut) (e e' : Bool) :
    Γ.halfArc a e = Γ.halfArc a e' := by
  have := not_not.1 ha
  cases e <;> cases e'
  exacts [rfl, this.symm, this, rfl]

theorem exists_halfArc_iff {r : Γ.Arc} (e : Bool) :
    (∃ a, Γ.halfArc a e = r) ↔ r ∈ range (Γ.leg e) := by
  rw [← range_slotArc]
  cases e
  · rfl
  · exact (Γ.perm.surjective.exists (p := fun b => Γ.slotArc true b = r)).symm

/-- The halves of an arc end on the boundary if they are two. -/
theorem halfArc_mem_range_iff (a : Γ.NumberedSlot) (e i : Bool) :
    Γ.halfArc a e ∈ range (Γ.leg !i) ↔ (a ∈ Γ.cut → i ≠ e) := by
  rw [← exists_halfArc_iff]
  constructor
  · rintro ⟨b, hb⟩ ha rfl
    obtain rfl := Γ.eq_of_halfArc_eq hb
    cases i
    exacts [ha hb, ha hb.symm]
  · intro h
    by_cases ha : a ∈ Γ.cut
    · exact ⟨a, by rw [Bool.not_eq.2 (h ha)]⟩
    · exact ⟨a, Γ.halfArc_eq ha _ _⟩

/-- **An upright graph as a graph with cut arcs**, without the arcs that meet no coupon. -/
def toCut : CutGraph W where
  coupons := Nat.card Γ.Coupon
  size c := Γ.size (Γ.couponEquiv c)
  size_pos _ := Γ.size_pos _
  perm := Γ.perm
  cut := Γ.cut
  coupon c := Γ.coupon (Γ.couponEquiv c)
  arc a e := Γ.arc (Γ.halfArc a e)
  isThick_coupon _ := Γ.isThick_coupon _
  isThick_arc a e := by
    have := Γ.isThick_arc (Γ.halfArc a e)
    rwa [show {i | Γ.halfArc a e ∉ range (Γ.leg !i)} = {i | a ∈ Γ.cut ∧ i = e} from
      ext fun i => by simp only [mem_ofPred_eq, Γ.halfArc_mem_range_iff]; tauto] at this
  arc_eq a ha := congrArg Γ.arc (Γ.halfArc_eq ha _ _)
  arc_start a := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon false ⟨Γ.couponEquiv a.1, a.2⟩
    refine ⟨δ, hδ, fun s hs z hz t ht => (H s hs z hz t ht).trans ?_⟩
    simp [level]
  arc_end a := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon true ⟨Γ.couponEquiv (Γ.perm a).1, (Γ.perm a).2⟩
    refine ⟨δ, hδ, fun s hs z hz t ht => Eq.trans ?_ (H s hs z hz t ht)⟩
    exact congrArg (fun t => Γ.arc (Γ.halfArc a true) (s, t, z)) (zero_add t).symm
  coupon_disjoint c c' h := Γ.coupon_disjoint _ _ (Γ.couponEquiv.injective.ne h)
  arc_disjoint a a' e e' ha := Γ.arc_disjoint _ _ fun H => ha (Γ.eq_of_halfArc_eq H)
  cut_disjoint a ha := Γ.arc_disjoint _ _ (Ne.symm ha)
  arc_coupon a e c p hp q hq H := by
    obtain ⟨top, i, hi, ht⟩ := Γ.arc_coupon _ (Γ.couponEquiv c) p hp q hq H
    have he : a ∈ Γ.cut → e = top := fun ha =>
      (Bool.ne_not.1 ((Γ.halfArc_mem_range_iff a e !top).1 (by
        rw [Bool.not_not]; exact ⟨_, hi⟩) ha).symm)
    cases top
    · exact .inl ⟨ht, congrArg Sigma.fst (Γ.eq_of_halfArc_eq (a := ⟨c, i⟩) (e := false) hi), he⟩
    · refine .inr ⟨ht, ?_, he⟩
      have := Γ.eq_of_halfArc_eq (a := Γ.perm.symm ⟨c, i⟩) (e := true)
        ((congrArg (Γ.slotArc true) (Γ.perm.apply_symm_apply _)).trans hi)
      exact congrArg Sigma.fst ((Γ.perm.symm_apply_eq).1 this)

/-- The arc that contains a strand. -/
def strandArc (r : Γ.toCut.Strand) : Γ.Arc :=
  Γ.halfArc r.1.1 r.1.2

theorem strandArc_strand (a : Γ.toCut.Arc) (e : Bool) :
    Γ.strandArc (Γ.toCut.strand a e) = Γ.halfArc a e := by
  rw [CutGraph.strand]
  split_ifs with ha
  · rfl
  · exact Γ.halfArc_eq (a := a) ha false e

theorem strandArc_legStrand (top : Bool) (a : Γ.toCut.Arc) :
    Γ.strandArc (Γ.toCut.legStrand top a) = Γ.slotArc top a := by
  cases top
  · exact Γ.strandArc_strand a false
  · exact (Γ.strandArc_strand _ true).trans
      (congrArg (Γ.slotArc true) (Γ.perm.apply_symm_apply a))

variable {Γ}

namespace IsTied

variable (h : Γ.IsTied)

include h

theorem exists_halfArc (r : Γ.Arc) : ∃ a e, Γ.halfArc a e = r := by
  obtain ⟨top, hr⟩ := h r
  obtain ⟨a, ha⟩ := (Γ.exists_halfArc_iff top).2 hr
  exact ⟨a, top, ha⟩

/-- The strands are the arcs. -/
theorem bijective_strandArc : Function.Bijective Γ.strandArc := by
  constructor
  · rintro ⟨⟨a, e⟩, he⟩ ⟨⟨a', e'⟩, he'⟩ H
    obtain rfl := Γ.eq_of_halfArc_eq H
    by_cases ha : a ∈ Γ.cut
    · cases e <;> cases e'
      exacts [rfl, (ha H.symm).elim, (ha H).elim, rfl]
    · obtain rfl : e = false := Bool.eq_false_iff.2 fun h => ha (he h)
      obtain rfl : e' = false := Bool.eq_false_iff.2 fun h => ha (he' h)
      rfl
  · intro r
    obtain ⟨a, e, rfl⟩ := h.exists_halfArc r
    exact ⟨Γ.toCut.strand a e, Γ.strandArc_strand a e⟩

/-- The graph with cut arcs refines the upright graph: it has the same coupons and arcs. -/
def refinement : Γ.toCut.toUpright.Refinement Γ id where
  continuous := continuous_id
  injective := Function.injective_id
  mapsTo_boundary := mapsTo_id _
  mapsTo_support := by
    rintro _ (hv | hv)
    · obtain ⟨c, hv⟩ := mem_iUnion.1 hv
      obtain ⟨c, rfl⟩ := Γ.couponEquiv.surjective c
      exact .inl (mem_iUnion.2 ⟨c, hv⟩)
    · obtain ⟨r, hv⟩ := mem_iUnion.1 hv
      obtain ⟨r, rfl⟩ := h.bijective_strandArc.2 r
      exact .inr (mem_iUnion.2 ⟨r, hv⟩)
  arc := Γ.strandArc
  coupon := Γ.couponEquiv.symm
  injective_coupon := Γ.couponEquiv.symm.injective
  size_eq c := congrArg Γ.size (Γ.couponEquiv.apply_symm_apply c)
  arc_leg top c i := by
    have key : ∀ {c c' : Γ.Coupon} (h : c = c') (i : Fin (Γ.size c)),
        (⟨c, i⟩ : Γ.Slot) = ⟨c', i.cast (congrArg Γ.size h)⟩ := by
      rintro _ _ rfl i
      rfl
    exact (Γ.strandArc_legStrand top _).trans
      (congrArg (Γ.leg top) (key (Γ.couponEquiv.apply_symm_apply c) i))
  coupon_eq c p _ := congrArg (fun c => Γ.coupon c p) (Γ.couponEquiv.apply_symm_apply c)
  arc_eq r q hq := ⟨q.2.1, hq.2.1, rfl⟩
  size_inserted c hc := (hc (Γ.couponEquiv.symm.surjective c)).elim
  arc_inserted c hc := (hc (Γ.couponEquiv.symm.surjective c)).elim
  coupon_inserted c hc := (hc (Γ.couponEquiv.symm.surjective c)).elim

/-- The ends of the cut arcs are those of the arcs on the boundary. -/
def tipEquiv : ↥Γ.cut × Bool ≃ {t : Γ.Arc × Bool // t.1 ∉ range (Γ.leg !t.2)} :=
  .ofBijective (fun a => ⟨(Γ.halfArc a.1 a.2, a.2), by
    rw [Γ.halfArc_mem_range_iff]; exact fun h => h a.1.2 rfl⟩) <| by
    constructor
    · rintro ⟨a, e⟩ ⟨a', e'⟩ H
      obtain ⟨H, rfl : e = e'⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 H)
      exact congrArg (·, e) (Subtype.ext (Γ.eq_of_halfArc_eq H))
    · rintro ⟨⟨r, e⟩, hr⟩
      obtain ⟨a, e', rfl⟩ := h.exists_halfArc r
      obtain ⟨ha, he⟩ : a ∈ Γ.cut ∧ e = e' := by
        simpa [Γ.halfArc_mem_range_iff, -mem_range] using hr
      subst he
      exact ⟨(⟨a, ha⟩, e), rfl⟩

end IsTied

end FurtherTheorems.GraphHQFT.UprightGraph

end
