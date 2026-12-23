/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.CouponChart

/-!
# Parts of cut graphs

The coupons of a cut graph are some of those of a larger one, and its whole arcs are whole there.  A
cut arc may be cut in the larger graph or be the beginning or the end of a whole arc.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Part`: parts of cut graphs.
* `FurtherTheorems.GraphHQFT.CutGraph.Part.slot`, `arc`, `strand`: the slots, the halves of arcs and
  the strands in the larger graph.
-/

open Function

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {V W : HQFT.Cobordism.{0} 2}

section Strands

variable (Γ : CutGraph V)

theorem coe_strand_false (a : Γ.Arc) : (Γ.strand a false : Γ.Arc × Bool) = (a, false) := by
  rw [strand]
  split_ifs <;> rfl

theorem coe_strand_true {a : Γ.Arc} (ha : a ∈ Γ.cut) :
    (Γ.strand a true : Γ.Arc × Bool) = (a, true) := by
  rw [strand, dif_pos ha]

theorem strand_fst (a : Γ.Arc) (e : Bool) : (Γ.strand a e).1.1 = a := by
  rw [strand]
  split_ifs <;> rfl

/-- A strand has the start of an arc, or the end of a cut arc. -/
def strandEquiv : Γ.Arc ⊕ Γ.cut ≃ Γ.Strand :=
  .ofBijective (Sum.elim (Γ.strand · false) fun a => Γ.strand a.1 true) <| by
    constructor
    · have key : ∀ x : Γ.Arc ⊕ Γ.cut, (Sum.elim (Γ.strand · false)
          (fun a : Γ.cut => Γ.strand a.1 true) x).1 =
            Sum.elim (fun a => (a, false)) (fun a => (a.1, true)) x := by
        rintro (a | ⟨a, ha⟩)
        exacts [Γ.coe_strand_false a, Γ.coe_strand_true ha]
      intro x y h
      replace h := (key x).symm.trans ((congrArg Subtype.val h).trans (key y))
      rcases x with a | ⟨a, ha⟩ <;> rcases y with b | ⟨b, hb⟩ <;> simp_all
    · rintro ⟨⟨a, e⟩, h⟩
      cases e
      · exact ⟨.inl a, Subtype.ext (Γ.coe_strand_false a)⟩
      · exact ⟨.inr ⟨a, h rfl⟩, Subtype.ext (Γ.coe_strand_true (h rfl))⟩

end Strands

/-- A cut graph is **a part** of another: its coupons are coupons there, of the same size, and its
whole arcs are whole arcs between the same slots. -/
structure Part (Γ : CutGraph V) (Δ : CutGraph W) where
  /-- The coupon in the larger graph. -/
  coupon : Fin Γ.coupons → Fin Δ.coupons
  size_eq : ∀ c, Γ.size c = Δ.size (coupon c)
  notMem_cut : ∀ a ∉ Γ.cut, ⟨coupon a.1, a.2.cast (size_eq a.1)⟩ ∉ Δ.cut
  perm_eq : ∀ a ∉ Γ.cut, Δ.perm ⟨coupon a.1, a.2.cast (size_eq a.1)⟩ =
    ⟨coupon (Γ.perm a).1, (Γ.perm a).2.cast (size_eq _)⟩

namespace Part

variable {Γ : CutGraph V} {Δ : CutGraph W} (F : Part Γ Δ)

/-- The slot in the larger graph. -/
def slot (a : Γ.Arc) : Δ.Arc :=
  ⟨F.coupon a.1, a.2.cast (F.size_eq a.1)⟩

/-- The arc of the larger graph with the half of an arc at its start (`false`) or at its end. -/
def arc (a : Γ.Arc) (e : Bool) : Δ.Arc :=
  cond e (Δ.perm.symm (F.slot (Γ.perm a))) (F.slot a)

theorem foot_arc (a : Γ.Arc) (e : Bool) : Δ.foot (F.arc a e) e = F.slot (Γ.foot a e) := by
  cases e
  · rfl
  · exact Δ.perm.apply_symm_apply _

theorem arc_of_notMem {a : Γ.Arc} (ha : a ∉ Γ.cut) (e : Bool) : F.arc a e = F.slot a := by
  cases e
  · rfl
  · exact (Equiv.symm_apply_eq _).2 (F.perm_eq a ha).symm

/-- The strand in the larger graph. -/
def strand (r : Γ.Strand) : Δ.Strand :=
  Δ.strand (F.arc r.1.1 r.1.2) r.1.2

theorem strand_strand (a : Γ.Arc) (e : Bool) :
    F.strand (Γ.strand a e) = Δ.strand (F.arc a e) e := by
  by_cases ha : a ∈ Γ.cut
  · rw [CutGraph.strand, dif_pos ha, strand]
  · have h : F.slot a ∉ Δ.cut := F.notMem_cut a ha
    rw [CutGraph.strand, dif_neg ha, strand, F.arc_of_notMem ha, F.arc_of_notMem ha,
      CutGraph.strand, CutGraph.strand, dif_neg h, dif_neg h]

/-- A whole arc of a part, in the larger graph. -/
def whole (r : {r : Γ.Strand // r.1.1 ∉ Γ.cut}) : {r : Δ.Strand // r.1.1 ∉ Δ.cut} :=
  ⟨F.strand r, by
    rw [strand, Δ.strand_fst, F.arc_of_notMem r.2]
    exact F.notMem_cut _ r.2⟩

theorem injective_slot (h : Injective F.coupon) : Injective F.slot := by
  rintro ⟨c, i⟩ ⟨d, j⟩ hij
  obtain rfl : c = d := h (congrArg Sigma.fst hij)
  simpa [slot] using hij

section Two

variable {V' : HQFT.Cobordism.{0} 2} {Γ' : CutGraph V'} {F' : Part Γ' Δ}
  (h : Bijective (Sum.elim F.coupon F'.coupon))

include h in
/-- Two parts with all coupons have all slots. -/
theorem bijective_slot : Bijective (Sum.elim F.slot F'.slot) := by
  refine ⟨(F.injective_slot (h.1.comp Sum.inl_injective)).sumElim
    (F'.injective_slot (h.1.comp Sum.inr_injective)) fun a b hab =>
      Sum.inl_ne_inr (h.1 (a₁ := .inl a.1) (a₂ := .inr b.1) (congrArg Sigma.fst hab)), ?_⟩
  rintro ⟨c, j⟩
  obtain ⟨c | c, rfl⟩ := h.2 c
  · exact ⟨.inl ⟨c, j.cast (F.size_eq c).symm⟩, rfl⟩
  · exact ⟨.inr ⟨c, j.cast (F'.size_eq c).symm⟩, rfl⟩

include h in
/-- Two parts with all coupons have all halves of arcs. -/
theorem bijective_arc (e : Bool) : Bijective (Sum.elim (F.arc · e) (F'.arc · e)) := by
  cases e
  · exact F.bijective_slot h
  · have key := (Δ.perm.symm.bijective.comp (F.bijective_slot h)).comp
      (Equiv.sumCongr Γ.perm Γ'.perm).bijective
    convert key using 1
    exact funext fun a => by cases a <;> rfl

end Two

end Part

end FurtherTheorems.GraphHQFT.CutGraph

end
