/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Embedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cut
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Embedding

/-!
# Embeddings of upright graphs as graphs with cut arcs

An embedding of an upright graph into a larger one, all of whose arcs are whole, gives one of the
graphs with cut arcs that they are.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding.toCut`: the embedding of a graph with cut arcs.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding.IsGlued.toCut`: then it is glued as one with cut
  arcs.
-/

open Set Function RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {V V' W : HQFT.Cobordism.{0} 2}

/-- An uncut arc is the strand at its start and at its end. -/
theorem CutGraph.legStrand_perm (Γ : CutGraph V) {a : Γ.Arc} (ha : a ∉ Γ.cut) :
    Γ.legStrand true (Γ.perm a) = Γ.legStrand false a := by
  rw [legStrand, legStrand, cond_true, cond_false, Equiv.symm_apply_apply, strand, strand,
    dif_neg ha, dif_neg ha]

namespace UprightGraph.Embedding

section Cut

variable {Γ : CutGraph V} {Υ : UprightGraph W} (F : Γ.toUpright.Embedding Υ)

theorem size_eq_couponEquiv (c : Fin Γ.coupons) :
    Γ.size c = Υ.size (Υ.couponEquiv (Υ.couponEquiv.symm (F.coupon c))) :=
  (F.size_eq c).trans (congrArg Υ.size (Υ.couponEquiv.apply_symm_apply _).symm)

/-- The place on the base of a coupon in the larger graph. -/
def slot (a : Γ.Arc) : Υ.NumberedSlot :=
  ⟨Υ.couponEquiv.symm (F.coupon a.1), a.2.cast (F.size_eq_couponEquiv a.1)⟩

theorem slotArc_slot (top : Bool) (a : Γ.Arc) : Υ.slotArc top (F.slot a) =
    F.arc (Γ.legStrand top a) := by
  have key : ∀ {c c' : Υ.Coupon} (h : c = c') {n : ℕ} (i : Fin n) (e : n = Υ.size c)
      (e' : n = Υ.size c'), (⟨c, i.cast e⟩ : Υ.Slot) = ⟨c', i.cast e'⟩ := by
    rintro _ _ rfl n i e e'
    rfl
  exact (congrArg (Υ.leg top) (key (Υ.couponEquiv.apply_symm_apply _) a.2
    (F.size_eq_couponEquiv a.1) (F.size_eq a.1))).trans (F.leg_eq top a.1 a.2)

theorem perm_slot {a : Γ.Arc} (ha : a ∉ Γ.cut) : Υ.perm (F.slot a) = F.slot (Γ.perm a) := by
  refine Υ.perm_eq ?_
  rw [slotArc_slot, slotArc_slot, Γ.legStrand_perm ha]

/-- The graph is a part of the larger one as a graph with cut arcs. -/
def toPart : Γ.Part Υ.toCut where
  coupon c := Υ.couponEquiv.symm (F.coupon c)
  size_eq := F.size_eq_couponEquiv
  notMem_cut a ha h := h (by
    show Υ.slotArc true (Υ.perm (F.slot a)) = Υ.slotArc false (F.slot a)
    rw [F.perm_slot ha, slotArc_slot, slotArc_slot, Γ.legStrand_perm ha])
  perm_eq a ha := F.perm_slot ha

theorem halfArc_toPart (a : Γ.Arc) (e : Bool) :
    Υ.halfArc (F.toPart.arc a e) e = F.arc (Γ.strand a e) := by
  cases e
  · exact F.slotArc_slot false a
  · refine (congrArg (Υ.slotArc true) (Υ.perm.apply_symm_apply _)).trans
      ((F.slotArc_slot true (Γ.perm a)).trans ?_)
    rw [CutGraph.legStrand, cond_true, Equiv.symm_apply_apply]

/-- **The embedding of a graph with cut arcs.** -/
def toCut : Γ.Embedding Υ.toCut where
  toPart := F.toPart
  map := F.map
  injective_map := F.injective_map
  isLocalCycleAt := F.isLocalCycleAt
  map_coupon c p hp := (F.map_coupon c p hp).trans
    (congrArg (fun c => Υ.coupon c p) (Υ.couponEquiv.apply_symm_apply _).symm)
  exists_map_arc a e p hp := by
    obtain ⟨t, ht, h⟩ := F.exists_map_arc (Γ.strand a e) p hp
    refine ⟨t, ht, ?_⟩
    rw [← F.halfArc_toPart] at h
    rwa [← Γ.thick_strand]
  map_tile a e h s hs z hz := by
    have h := F.map_end (Γ.strand a e) e (F.halfArc_toPart a e ▸
      (Υ.halfArc_mem_range_iff _ e e).not.2 fun h' => h' h rfl) s hs z hz
    rw [← F.halfArc_toPart] at h
    rw [CutGraph.tile, ← Γ.thick_strand]
    exact h

/-- The strand of the larger graph that contains a strand is the arc with it. -/
theorem strandArc_toCut (r : Γ.Strand) : Υ.strandArc (F.toCut.strand r) = F.arc r :=
  (Υ.strandArc_strand _ _).trans ((F.halfArc_toPart _ _).trans
    (congrArg F.arc (Γ.strand_eq_iff.2 ⟨rfl, fun _ => rfl⟩)))

end Cut

/-- The strands of an upright graph as one with cut arcs are embedded with its arcs. -/
def strands {Γ : UprightGraph V} {Υ : UprightGraph W} (F : Γ.Embedding Υ) :
    Γ.toCut.toUpright.Embedding Υ where
  map := F.map
  injective_map := F.injective_map
  isLocalCycleAt := F.isLocalCycleAt
  coupon c := F.coupon (Γ.couponEquiv c)
  size_eq _ := F.size_eq _
  arc r := F.arc (Γ.strandArc r)
  leg_eq top c i := (F.leg_eq top _ i).trans
    (congrArg F.arc (Γ.strandArc_legStrand top ⟨c, i⟩).symm)
  map_coupon _ := F.map_coupon _
  exists_map_arc _ := F.exists_map_arc _
  map_end _ := F.map_end _

section Two

variable {Γ : UprightGraph V} {Γ' : UprightGraph V'} {Υ : UprightGraph W} {F : Γ.Embedding Υ}
  {F' : Γ'.Embedding Υ}

/-- An end of a strand is attached to a coupon if that of its arc is. -/
theorem strandArc_mem_range_iff {r : Γ.toCut.Strand} {e : Bool} :
    Γ.strandArc r ∈ range (Γ.leg e) ↔ r ∈ range (Γ.toCut.legStrand e) := by
  have h₁ := Γ.halfArc_mem_range_iff r.1.1 r.1.2 !e
  have h₂ := Γ.toCut.exists_legStrand_iff (r := r) (e := !e)
  rw [Bool.not_not] at h₁ h₂
  exact h₁.trans (Iff.trans (forall_congr' fun _ => ne_comm) h₂.symm)

/-- **A glued upright graph**, with the strands of the first part in place of its arcs. -/
theorem IsGlued.strands (h : F.IsGlued F') (hΓ : Γ.IsTied) : F.strands.IsGlued F' where
  bijective_coupon := by
    have := h.bijective_coupon.comp (Γ.couponEquiv.sumCongr (Equiv.refl _)).bijective
    rwa [show Sum.elim F.coupon F'.coupon ∘ Γ.couponEquiv.sumCongr (Equiv.refl _) =
      Sum.elim F.strands.coupon F'.coupon from funext fun c => by cases c <;> rfl] at this
  range_union := h.range_union
  mem_boundary := h.mem_boundary
  goesOn r e hr := h.goesOn _ e (mt strandArc_mem_range_iff.1 hr)
  goesOn' r e hr h' := by
    obtain ⟨r', hr', H⟩ := h.goesOn' r e hr h'
    obtain ⟨r', rfl⟩ := hΓ.bijective_strandArc.2 r'
    exact ⟨r', mt strandArc_mem_range_iff.2 hr', H⟩

end Two

section Cut

variable {Γ : CutGraph V} {Γ' : CutGraph V'} {Υ : UprightGraph W} {F : Γ.toUpright.Embedding Υ}
  {F' : Γ'.toUpright.Embedding Υ}

theorem GoesOn.toCut (h : F.GoesOn F') : F.toCut.GoesOn F'.toCut := by
  intro a ha e hc
  have hs : Γ.strand a e = ⟨(a, e), fun _ => ha⟩ := dif_pos ha
  obtain ⟨r, hr, he, H⟩ := h (Γ.strand a e) e
    (fun h => Γ.exists_legStrand_iff.1 h (hs ▸ ha) (congrArg (·.1.2) hs))
    (F.halfArc_toPart a e ▸ (Υ.halfArc_mem_range_iff _ e e).2 fun h => (hc h).elim)
  obtain ⟨ha', he'⟩ : r.1.1 ∈ Γ'.cut ∧ r.1.2 = !e := by
    by_contra h
    have := (Γ'.exists_legStrand_iff (e := !e)).2 fun h₁ h₂ => h ⟨h₁, h₂⟩
    rw [Bool.not_not] at this
    exact hr this
  refine ⟨r.1.1, ha', Υ.eq_of_halfArc_eq ((F'.halfArc_toPart r.1.1 !e).trans (Eq.trans ?_
    (he.trans (F.halfArc_toPart a e).symm))), fun s hs' z hz => ?_⟩
  · exact congrArg F'.arc (Γ'.strand_eq_iff.2 ⟨rfl, fun _ => he'.symm⟩)
  · refine Eq.trans ?_ ((H s hs' z hz).trans ?_)
    · exact congrArg (fun e' => F'.map (Γ'.arc r.1.1 e' (s, level !e, z))) he'.symm
    · exact congrArg (fun r : Γ.Strand => F.map (Γ.thick r (s, level e, z))) hs

theorem IsGlued.toCut (h : F.IsGlued F') : F.toCut.IsGlued F'.toCut where
  bijective_coupon := by
    have := Υ.couponEquiv.symm.bijective.comp h.bijective_coupon
    rw [Sum.comp_elim] at this
    exact this
  range_union := h.range_union
  mem_boundary := h.mem_boundary
  goesOn := h.goesOn.toCut
  goesOn' := h.goesOn'.toCut

end Cut

end UprightGraph.Embedding

end FurtherTheorems.GraphHQFT

end
