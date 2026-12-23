/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Straight

/-!
# Ribbon graphs as graphs with cut arcs

A ribbon graph whose coupons are upright and whose arcs all meet a coupon is an upright graph with
cut arcs.  Its arcs from a coupon to the boundary and from the boundary to a coupon are as many, and
they are put together in pairs to the cut arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsTied`: ribbon graphs of this kind.
* `FurtherTheorems.GraphHQFT.IsTied.toCutGraph`: the upright graph with cut arcs.
* `FurtherTheorems.GraphHQFT.IsTied.strandEquiv`: its strands are the arcs of the ribbon graph.
* `FurtherTheorems.GraphHQFT.IsTied.tipEquiv`: the ends on the boundary.

## Main results

* `FurtherTheorems.GraphHQFT.IsTied.support_toCutGraph`: both graphs have the same points.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- A partial matching of the elements of a finite type extends to a permutation. -/
theorem exists_perm_of_injective {α β : Type*} [Finite α] {f g : α → β} (hf : f.Injective)
    (hg : g.Injective) : ∃ π : Equiv.Perm α, ∀ a b, g b = f a → π a = b := by
  classical
  have := Fintype.ofFinite α
  let e : {a // ∃ b, g b = f a} ≃ {b // ∃ a, g b = f a} :=
    { toFun a := ⟨a.2.choose, a.1, a.2.choose_spec⟩
      invFun b := ⟨b.2.choose, b.1, b.2.choose_spec⟩
      left_inv a := Subtype.ext (hf <| by
        rw [← Exists.choose_spec (p := fun a' => g a.2.choose = f a') ⟨a.1, a.2.choose_spec⟩]
        exact a.2.choose_spec)
      right_inv b := Subtype.ext (hg <| by
        rw [Exists.choose_spec (p := fun b' => g b' = f b.2.choose) ⟨b.1, b.2.choose_spec⟩]
        exact b.2.choose_spec.symm) }
  refine ⟨e.extendSubtype, fun a b h => hg ?_⟩
  rw [e.extendSubtype_apply_of_mem a ⟨b, h⟩, h]
  exact Exists.choose_spec (p := fun b' => g b' = f a) ⟨b, h⟩

variable {W : HQFT.Cobordism.{0} 2}

/-- The coupons of the ribbon graph `Γ` are upright and each of its arcs meets one. -/
structure IsTied (Γ : RibbonGraph W) : Prop where
  isUprightAt : ∀ c, IsUprightAt Γ c
  exists_leg : ∀ r, ∃ e c top, (r, e) ∈ Γ.legs c top

namespace IsTied

variable {Γ : RibbonGraph W} (h : IsTied Γ)

/-- A place on the bottom base of a coupon, and also the place above it on the top base. -/
abbrev Slot (Γ : RibbonGraph W) : Type :=
  (c : Fin Γ.coupons) × Fin (Γ.legs c false).length

include h in
theorem length_eq (c : Fin Γ.coupons) (top : Bool) :
    (Γ.legs c false).length = (Γ.legs c top).length := by
  cases top
  exacts [rfl, (h.isUprightAt c).1.symm]

/-- The arc that starts at a place on a bottom base (`false`) or ends at one on a top base. -/
def slotArc (top : Bool) (a : Slot Γ) : Fin Γ.arcs :=
  ((Γ.legs a.1 top).get (a.2.cast (h.length_eq a.1 top))).1

theorem get_slot (top : Bool) (a : Slot Γ) :
    (Γ.legs a.1 top).get (a.2.cast (h.length_eq a.1 top)) = (h.slotArc top a, !top) :=
  Prod.ext rfl ((h.isUprightAt a.1).2.2 top _)

theorem injective_slotArc (top : Bool) : (h.slotArc top).Injective := by
  rintro ⟨c, i⟩ ⟨c', j⟩ e
  have key := Γ.leg_unique ((h.get_slot top ⟨c, i⟩).trans (Eq.trans (by rw [e])
    (h.get_slot top ⟨c', j⟩).symm))
  obtain ⟨rfl, -, hij⟩ := key
  exact congrArg (Sigma.mk c) (Fin.ext hij)

theorem exists_slotArc {r : Fin Γ.arcs} {e top : Bool} {c : Fin Γ.coupons}
    (hr : (r, e) ∈ Γ.legs c top) : e = !top ∧ ∃ i, h.slotArc top ⟨c, i⟩ = r := by
  obtain ⟨i, hi⟩ := List.get_of_mem hr
  have he := (h.isUprightAt c).2.2 top i
  rw [hi] at he
  exact ⟨he, i.cast (h.length_eq c top).symm, congrArg Prod.fst hi⟩

/-- The permutation that leads from the start of an arc to its end. -/
def perm : Equiv.Perm (Slot Γ) :=
  (exists_perm_of_injective (h.injective_slotArc false) (h.injective_slotArc true)).choose

theorem perm_eq {a b : Slot Γ} (hab : h.slotArc true b = h.slotArc false a) : h.perm a = b :=
  (exists_perm_of_injective (h.injective_slotArc false) (h.injective_slotArc true)).choose_spec
    a b hab

/-- The arc that starts at a place on a bottom base, or the arc that ends at the place on a top base
which the permutation assigns to it. -/
def halfArc (a : Slot Γ) (e : Bool) : Fin Γ.arcs :=
  cond e (h.slotArc true (h.perm a)) (h.slotArc false a)

/-- The places where these are two arcs. -/
def cut : Set (Slot Γ) :=
  {a | h.halfArc a true ≠ h.halfArc a false}

theorem eq_of_halfArc_eq {a a' : Slot Γ} {e e' : Bool} (H : h.halfArc a e = h.halfArc a' e') :
    a = a' := by
  cases e <;> cases e'
  · exact h.injective_slotArc false H
  · exact h.perm.injective (h.perm_eq H.symm)
  · exact h.perm.injective (h.perm_eq H).symm
  · exact h.perm.injective (h.injective_slotArc true H)

theorem halfArc_eq {a : Slot Γ} (ha : a ∉ h.cut) (e e' : Bool) :
    h.halfArc a e = h.halfArc a e' := by
  have := not_not.1 ha
  cases e <;> cases e'
  exacts [rfl, this.symm, this, rfl]

/-- The start of an arc is attached to its place on a bottom base, the end of an arc to its place on
a top base. -/
theorem mem_legs (a : Slot Γ) (e : Bool) :
    (h.halfArc a e, !e) ∈ Γ.legs (cond e (h.perm a) a).1 e := by
  cases e
  · exact h.get_slot false a ▸ List.get_mem _ _
  · exact h.get_slot true (h.perm a) ▸ List.get_mem _ _

theorem forall_notMem_iff (a : Slot Γ) (e i : Bool) :
    (∀ c top, (h.halfArc a e, i) ∉ Γ.legs c top) ↔ a ∈ h.cut ∧ i = e := by
  constructor
  · intro H
    obtain rfl : i = e := by
      by_contra hi
      obtain rfl : i = !e := Bool.eq_not.2 hi
      exact H _ _ (h.mem_legs a e)
    refine ⟨fun ha => ?_, rfl⟩
    have := h.mem_legs a !i
    rw [Bool.not_not, h.halfArc_eq (not_not.2 ha) (!i) i] at this
    exact H _ _ this
  · rintro ⟨ha, rfl⟩ c top hm
    obtain ⟨hi, j, hj⟩ := h.exists_slotArc hm
    cases i <;> cases top <;> cases hi
    · exact ha ((congrArg (h.slotArc true) (h.perm_eq hj)).trans hj)
    · refine ha ?_
      have := h.perm.injective (h.perm_eq hj.symm)
      exact hj.symm.trans (congrArg (h.slotArc false) this)

/-- **A ribbon graph as an upright graph with cut arcs.** -/
def toCutGraph : CutGraph W where
  coupons := Γ.coupons
  size c := (Γ.legs c false).length
  size_pos c := (h.isUprightAt c).2.1
  perm := h.perm
  cut := h.cut
  coupon := Γ.coupon
  arc a e := Γ.arc (h.halfArc a e)
  isThick_coupon := Γ.isThick_coupon
  isThick_arc a e := by
    have := Γ.isThick_arc (h.halfArc a e)
    rwa [show {i | ∀ c top, (h.halfArc a e, i) ∉ Γ.legs c top} = {i | a ∈ h.cut ∧ i = e} from
      ext fun i => h.forall_notMem_iff a e i] at this
  arc_eq a ha := congrArg Γ.arc (h.halfArc_eq ha _ _)
  arc_start a := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon a.1 false a.2
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    have := H s hs z hz t ht
    rw [show (Γ.legs a.1 false).get a.2 = (h.halfArc a false, true) from h.get_slot false a] at this
    simpa [joint, level] using this
  arc_end a := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon (h.perm a).1 true
      ((h.perm a).2.cast (h.length_eq (h.perm a).1 true))
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    have := H s hs z hz t ht
    rw [show (Γ.legs (h.perm a).1 true).get _ = (h.halfArc a true, false) from
      h.get_slot true (h.perm a)] at this
    simpa [joint, level, h.length_eq (h.perm a).1 true] using this
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint a a' e e' ha := Γ.arc_disjoint _ _ fun H => ha (h.eq_of_halfArc_eq H)
  cut_disjoint a ha := Γ.arc_disjoint _ _ (Ne.symm ha)
  arc_coupon a e c p hp q hq H := by
    obtain ⟨i, top, hm, ht⟩ := Γ.arc_coupon _ c p hp q hq H
    obtain ⟨rfl, j, hj⟩ := h.exists_slotArc hm
    have he : a ∈ h.cut → e = top := fun ha => by
      by_contra he
      exact (h.forall_notMem_iff a e e).2 ⟨ha, rfl⟩ c top (by rwa [Bool.eq_not.2 he] at hm ⊢)
    cases top
    · exact .inl ⟨ht, congrArg Sigma.fst (h.eq_of_halfArc_eq (a := ⟨c, j⟩) (e := false) hj), he⟩
    · refine .inr ⟨ht, ?_, he⟩
      have := h.eq_of_halfArc_eq (a := h.perm.symm ⟨c, j⟩) (e := true)
        ((congrArg (h.slotArc true) (h.perm.apply_symm_apply _)).trans hj)
      exact congrArg Sigma.fst ((h.perm.symm_apply_eq).1 this)

/-- An arc of the ribbon graph starts at an input or ends at an output. -/
theorem exists_halfArc (r : Fin Γ.arcs) : ∃ a e, h.halfArc a e = r := by
  obtain ⟨e, c, top, hr⟩ := h.exists_leg r
  obtain ⟨-, i, hi⟩ := h.exists_slotArc hr
  cases top
  · exact ⟨⟨c, i⟩, false, hi⟩
  · exact ⟨h.perm.symm ⟨c, i⟩, true,
      (congrArg (h.slotArc true) (h.perm.apply_symm_apply _)).trans hi⟩

/-- Both graphs have the same points. -/
theorem support_toCutGraph : h.toCutGraph.support = Γ.support := by
  refine congrArg (_ ∪ ·) (Subset.antisymm ?_ ?_)
  · exact iUnion_subset fun a => iUnion_subset fun e =>
      subset_iUnion (fun r => Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) (h.halfArc a e)
  · refine iUnion_subset fun r => ?_
    obtain ⟨a, e, rfl⟩ := h.exists_halfArc r
    exact subset_iUnion₂ (s := fun a e => h.toCutGraph.arc a e '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) a e

/-- The strands are the arcs of the ribbon graph. -/
def strandEquiv : h.toCutGraph.Strand ≃ Fin Γ.arcs :=
  .ofBijective (fun r => h.halfArc r.1.1 r.1.2) <| by
    constructor
    · rintro ⟨⟨a, e⟩, he⟩ ⟨⟨a', e'⟩, he'⟩ H
      obtain rfl := h.eq_of_halfArc_eq H
      by_cases ha : a ∈ h.cut
      · cases e <;> cases e'
        exacts [rfl, (ha H.symm).elim, (ha H).elim, rfl]
      · obtain rfl : e = false := Bool.eq_false_iff.2 fun h => ha (he h)
        obtain rfl : e' = false := Bool.eq_false_iff.2 fun h => ha (he' h)
        rfl
    · intro r
      obtain ⟨a, e, rfl⟩ := h.exists_halfArc r
      by_cases ha : a ∈ h.cut
      · exact ⟨⟨(a, e), fun _ => ha⟩, rfl⟩
      · exact ⟨⟨(a, false), fun h => (Bool.false_ne_true h).elim⟩, h.halfArc_eq ha _ _⟩

theorem strandEquiv_strand (a : h.toCutGraph.Arc) (e : Bool) :
    h.strandEquiv (h.toCutGraph.strand a e) = h.halfArc a e := by
  rw [CutGraph.strand]
  split_ifs with ha
  · rfl
  · exact h.halfArc_eq (a := a) ha false e

theorem thick_strandEquiv (r : h.toCutGraph.Strand) :
    Γ.arc (h.strandEquiv r) = h.toCutGraph.thick r :=
  rfl

/-- The ends of the halves of the cut arcs on the boundary are those of the arcs of the ribbon
graph. -/
def tipEquiv : ↥h.cut × Bool ≃ {t : Fin Γ.arcs × Bool // ∀ c top, t ∉ Γ.legs c top} :=
  .ofBijective
    (fun a => ⟨(h.halfArc a.1 a.2, a.2), (h.forall_notMem_iff _ _ _).2 ⟨a.1.2, rfl⟩⟩) <| by
    constructor
    · rintro ⟨a, e⟩ ⟨a', e'⟩ H
      obtain ⟨H, rfl : e = e'⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 H)
      exact congrArg (·, e) (Subtype.ext (h.eq_of_halfArc_eq H))
    · rintro ⟨⟨r, e⟩, hr⟩
      obtain ⟨a, e', rfl⟩ := h.exists_halfArc r
      obtain ⟨ha, rfl⟩ := (h.forall_notMem_iff _ _ _).1 hr
      exact ⟨(⟨a, ha⟩, e), rfl⟩

/-- The tiles in which the cut arcs end. -/
theorem tile_toCutGraph (a : ↥h.cut) (e : Bool) (q : ℝ × ℝ) : h.toCutGraph.tile a.1 e q =
    Γ.arc (h.tipEquiv (a, e)).1.1 (q.1, level (h.tipEquiv (a, e)).1.2, q.2) :=
  rfl

end IsTied

end FurtherTheorems.GraphHQFT

end
