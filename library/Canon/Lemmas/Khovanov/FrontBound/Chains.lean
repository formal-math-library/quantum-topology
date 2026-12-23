/-
Chains of a partly smoothed front: pairing of the free ends, cusps on the chains, and joining two
ends.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto

/-!
# Chains with cusps

A relation `R` on a finite set of ends describes a partly smoothed front: its classes are chains,
each with exactly two ends in the set `free`, and closed curves, named in `closed`.  Every chain
carries a number of cusps, odd exactly when it leaves its two ends on the same side, and a chain
without cusps that leaves an end to the right ends at a later one.  Joining two free ends `a`, `b`
by an arc with `e` cusps, where `e` may be negative as long as every new chain keeps a cusp, gives
the chains of the larger relation, and the budget `∑ cusps over free ends + 4 · closed curves`
grows by at most `2 e`.

## Main definitions and results

* `KhovanovB.FrontBound.Chains`: the data.
* `KhovanovB.FrontBound.Chains.glue`: joining two ends.
* `KhovanovB.FrontBound.Chains.congr`: the chains of a relation with the same classes.
-/

namespace KhovanovB

namespace FrontBound

open Relation

/-- The classes of the relation `R`: chains pairing the ends in `free`, with their numbers of
cusps, and closed curves. -/
structure Chains {α : Type*} (R : α → α → Prop) (free : Finset α) (right : α → Prop)
    (idx : α → ℕ) where
  /-- The other end of the chain at a free end. -/
  partner : α → α
  /-- An end that names the class of an end. -/
  name : α → α
  /-- The number of cusps on the chain at a free end. -/
  cusps : α → ℕ
  /-- The names of the closed curves. -/
  closed : Finset α
  /-- The other end is free. -/
  partner_mem : ∀ d ∈ free, partner d ∈ free
  /-- The other end of the other end is the end. -/
  partner_partner : ∀ d ∈ free, partner (partner d) = d
  /-- A chain has two different ends. -/
  partner_ne : ∀ d ∈ free, partner d ≠ d
  /-- The name of a class lies in it. -/
  eqvGen_name : ∀ x, EqvGen R x (name x)
  /-- Related ends have the same name. -/
  name_eq : ∀ x y, R x y → name x = name y
  /-- Two free ends are in one class exactly when they are the ends of one chain. -/
  name_eq_iff : ∀ d ∈ free, ∀ d' ∈ free, name d = name d' ↔ d' = d ∨ d' = partner d
  /-- Every class is a chain or one of the closed curves. -/
  cover : ∀ x, (∃ d ∈ free, name x = name d) ∨ name x ∈ closed
  /-- The two ends of a chain see the same cusps. -/
  cusps_partner : ∀ d ∈ free, cusps (partner d) = cusps d
  /-- The cusps are odd exactly when both ends are left on the same side. -/
  odd_cusps : ∀ d ∈ free, Odd (cusps d) ↔ (right d ↔ right (partner d))
  /-- A chain without cusps that leaves an end to the right ends at a later one. -/
  idx_lt : ∀ d ∈ free, cusps d = 0 → right d → idx d < idx (partner d)

namespace Chains

variable {α : Type*} {R : α → α → Prop} {free : Finset α} {right : α → Prop} {idx : α → ℕ}

/-- Twice the cusps on the chains, plus four for every closed curve. -/
def budget (C : Chains R free right idx) : ℕ :=
  ∑ d ∈ free, C.cusps d + 4 * C.closed.card

/-- The name is constant on the classes. -/
theorem name_eq_of_eqvGen (C : Chains R free right idx) {x y : α} (h : EqvGen R x y) :
    C.name x = C.name y := by
  induction h with
  | rel a b h => exact C.name_eq a b h
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The two ends of a chain have the same name. -/
theorem name_partner (C : Chains R free right idx) {d : α} (hd : d ∈ free) :
    C.name (C.partner d) = C.name d :=
  ((C.name_eq_iff d hd _ (C.partner_mem d hd)).2 (Or.inr rfl)).symm

/-- The chains of a relation with the same classes. -/
def congr (C : Chains R free right idx) {R' : α → α → Prop} {free' : Finset α}
    (h : ∀ x y, R x y → EqvGen R' x y) (h' : ∀ x y, R' x y → EqvGen R x y) (hfree : free = free') :
    Chains R' free' right idx where
  partner := C.partner
  name := C.name
  cusps := C.cusps
  closed := C.closed
  partner_mem := hfree ▸ C.partner_mem
  partner_partner := hfree ▸ C.partner_partner
  partner_ne := hfree ▸ C.partner_ne
  eqvGen_name x := by
    have hx := C.eqvGen_name x
    generalize C.name x = y at hx
    induction hx with
    | rel a b hab => exact h a b hab
    | refl a => exact EqvGen.refl _
    | symm a b _ ih => exact ih.symm _ _
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
  name_eq x y hxy := C.name_eq_of_eqvGen (h' x y hxy)
  name_eq_iff := hfree ▸ C.name_eq_iff
  cover := hfree ▸ C.cover
  cusps_partner := hfree ▸ C.cusps_partner
  odd_cusps := hfree ▸ C.odd_cusps
  idx_lt := hfree ▸ C.idx_lt

/-- The budget of the chains of a relation with the same classes. -/
theorem budget_congr (C : Chains R free right idx) {R' : α → α → Prop} {free' : Finset α}
    (h : ∀ x y, R x y → EqvGen R' x y) (h' : ∀ x y, R' x y → EqvGen R x y)
    (hfree : free = free') : (C.congr h h' hfree).budget = C.budget := by
  subst hfree
  rfl

/-- The relation `R` with the ends `a` and `b` joined. -/
def Joined (R : α → α → Prop) (a b : α) (x y : α) : Prop :=
  R x y ∨ (x = a ∧ y = b)

/-- **Joining two free ends** by an arc with `e` cusps, odd exactly when the two ends are left on
the same side, such that the new curve has at least two cusps if it is closed and at least one
otherwise: the chains of the larger relation, and their budget. -/
theorem glue [DecidableEq α] (C : Chains R free right idx) {a b : α} (ha : a ∈ free)
    (hb : b ∈ free) (hab : a ≠ b) (e : ℤ) (hodd : Odd e ↔ (right a ↔ right b))
    (hclosed : C.partner a = b → 2 ≤ (C.cusps a : ℤ) + e)
    (hopen : C.partner a ≠ b → 1 ≤ (C.cusps a : ℤ) + C.cusps b + e) :
    ∃ C' : Chains (Joined R a b) ((free.erase a).erase b) right idx,
      (C'.budget : ℤ) ≤ C.budget + 2 * e ∧
      ∀ d ∈ (free.erase a).erase b, C.cusps d ≤ C'.cusps d ∨ 1 ≤ C'.cusps d := by
  classical
  set pa := C.partner a with hpa
  set pb := C.partner b with hpb
  set nw := ((C.cusps a : ℤ) + C.cusps b + e).toNat with hnw
  have hpam := C.partner_mem a ha
  have hpbm := C.partner_mem b hb
  have hppa : C.partner pa = a := C.partner_partner a ha
  have hppb : C.partner pb = b := C.partner_partner b hb
  have hinj : ∀ {x y}, x ∈ free → y ∈ free → C.partner x = C.partner y → x = y :=
    fun {x y} hx hy h => by rw [← C.partner_partner x hx, h, C.partner_partner y hy]
  have hmem : ∀ {d}, d ∈ (free.erase a).erase b ↔ d ≠ b ∧ d ≠ a ∧ d ∈ free := by
    simp [Finset.mem_erase]
  have hname : ∀ {d}, d ∈ (free.erase a).erase b →
      (C.name d = C.name a ↔ d = pa) ∧ (C.name d = C.name b ↔ d = pb) := by
    intro d hd
    obtain ⟨hdb, hda, hdf⟩ := hmem.1 hd
    refine ⟨?_, ?_⟩ <;> rw [eq_comm, C.name_eq_iff _ (by assumption) d hdf]
    · exact or_iff_right hda
    · exact or_iff_right hdb
  let partner' : α → α := fun d => if d = pa then pb else if d = pb then pa else C.partner d
  let cusps' : α → ℕ := fun d => if d = pa ∨ d = pb then nw else C.cusps d
  let name' : α → α := fun x => if C.name x = C.name a then C.name b else C.name x
  have hna : C.partner a = b → C.name a = C.name b := fun h => by
    rw [← h, C.name_partner ha]
  have hopen' : ∀ {d}, d ∈ (free.erase a).erase b → d = pa ∨ d = pb → C.partner a ≠ b := by
    intro d hd hd' h
    obtain ⟨hdb, hda, -⟩ := hmem.1 hd
    rcases hd' with rfl | rfl
    · exact hdb (hpa.trans h)
    · exact hda (by rw [hpb, ← h, hppa])
  refine ⟨{
    partner := partner'
    name := name'
    cusps := cusps'
    closed := if C.partner a = b then insert (C.name b) C.closed else C.closed
    partner_mem := ?_
    partner_partner := ?_
    partner_ne := ?_
    eqvGen_name := ?_
    name_eq := ?_
    name_eq_iff := ?_
    cover := ?_
    cusps_partner := ?_
    odd_cusps := ?_
    idx_lt := ?_ }, ?_, ?_⟩
  · intro d hd
    obtain ⟨hdb, hda, hdf⟩ := hmem.1 hd
    rw [hmem]
    simp only [partner']
    split_ifs with h1 h2
    · have := hopen' hd (Or.inl h1)
      exact ⟨C.partner_ne b hb, fun e => this (by rw [← e]; exact hppb), hpbm⟩
    · have := hopen' hd (Or.inr h2)
      exact ⟨this, C.partner_ne a ha, hpam⟩
    · exact ⟨fun e => h2 (by rw [hpb, ← e, C.partner_partner d hdf]),
        fun e => h1 (by rw [hpa, ← e, C.partner_partner d hdf]), C.partner_mem d hdf⟩
  · intro d hd
    obtain ⟨hdb, hda, hdf⟩ := hmem.1 hd
    have hne : pb ≠ pa := fun h => hab (hinj ha hb h.symm)
    simp only [partner']
    by_cases h1 : d = pa
    · rw [if_pos h1, if_neg hne, if_pos rfl, h1]
    · by_cases h2 : d = pb
      · rw [if_neg h1, if_pos h2, if_pos rfl, h2]
      · have h3 : C.partner d ≠ pa := fun h => hda (hinj hdf ha h)
        have h4 : C.partner d ≠ pb := fun h => hdb (hinj hdf hb h)
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, C.partner_partner d hdf]
  · intro d hd
    obtain ⟨hdb, hda, hdf⟩ := hmem.1 hd
    simp only [partner']
    split_ifs with h1 h2
    · rw [h1]
      exact fun h => hab (hinj ha hb h.symm)
    · rw [h2]
      exact fun h => hab (hinj ha hb h)
    · exact C.partner_ne d hdf
  · intro x
    have hj : EqvGen (Joined R a b) a b := EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    have hx : EqvGen (Joined R a b) x (C.name x) :=
      (C.eqvGen_name x).mono fun _ _ h => Or.inl h
    simp only [name']
    split_ifs with h
    · rw [h] at hx
      exact hx.trans _ _ _ ((((C.eqvGen_name a).mono fun _ _ h => Or.inl h).symm _ _).trans _ _ _
        (hj.trans _ _ _
          ((C.eqvGen_name b).mono fun _ _ h => Or.inl h)))
    · exact hx
  · rintro x y (h | ⟨rfl, rfl⟩)
    · simp only [name', C.name_eq x y h]
    · simp only [name', if_true]
      split_ifs <;> rfl
  · intro d hd d' hd'
    obtain ⟨hdb, hda, hdf⟩ := hmem.1 hd
    obtain ⟨hdb', hda', hdf'⟩ := hmem.1 hd'
    have key := C.name_eq_iff d hdf d' hdf'
    have e1 := hname hd
    have e2 := hname hd'
    simp only [name', partner', e1.1, e2.1]
    by_cases h1 : d = pa
    · by_cases h2 : d' = pa
      · simp [h1, h2]
      · rw [if_pos h1, if_neg h2, if_pos h1, eq_comm, e2.2]
        exact ⟨Or.inr, fun h => h.resolve_left fun e => h2 (e.trans h1)⟩
    · by_cases h2 : d' = pa
      · rw [if_neg h1, if_pos h2, e1.2, if_neg h1]
        constructor
        · intro h
          exact Or.inr (by rw [if_pos h, h2])
        · rintro (h | h)
          · exact absurd (h ▸ h2) h1
          · by_contra h3
            rw [if_neg h3] at h
            exact hda (hinj hdf ha (h.symm.trans h2))
      · rw [if_neg h1, if_neg h2, if_neg h1, key]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · refine Or.inr ?_
            rw [if_neg fun (h3 : d = pb) => hdb' ?_]
            · exact h
            · rw [h, h3, hppb]
        · rintro (h | h)
          · exact Or.inl h
          · by_cases h3 : d = pb
            · rw [if_pos h3] at h
              exact absurd h h2
            · rw [if_neg h3] at h
              exact Or.inr h
  · intro x
    have htarget : C.partner a ≠ b → ∃ d ∈ (free.erase a).erase b, name' d = C.name b := by
      intro h
      refine ⟨pb, hmem.2 ⟨C.partner_ne b hb, fun e => h (by rw [← e]; exact hppb), hpbm⟩, ?_⟩
      simp only [name', hpb, C.name_partner hb]
      split_ifs <;> rfl
    by_cases hx : C.name x = C.name a
    · simp only [name', if_pos hx]
      by_cases h : C.partner a = b
      · rw [if_pos h]
        exact Or.inr (Finset.mem_insert_self _ _)
      · obtain ⟨d, hd, e⟩ := htarget h
        exact Or.inl ⟨d, hd, e.symm⟩
    · simp only [name', if_neg hx]
      rcases C.cover x with ⟨d, hd, he⟩ | hcl
      · by_cases hdb : d = b
        · subst hdb
          by_cases h : C.partner a = d
          · exact absurd (he.trans (hna h).symm) hx
          · obtain ⟨d', hd', e⟩ := htarget h
            exact Or.inl ⟨d', hd', he.trans e.symm⟩
        · have hda : d ≠ a := fun e => hx (e ▸ he)
          refine Or.inl ⟨d, hmem.2 ⟨hdb, hda, hd⟩, ?_⟩
          rw [if_neg (he ▸ hx), he]
      · refine Or.inr ?_
        split_ifs
        · exact Finset.mem_insert_of_mem hcl
        · exact hcl
  · intro d hd
    obtain ⟨hdb, hda, hdf⟩ := hmem.1 hd
    simp only [cusps', partner']
    by_cases h1 : d = pa
    · simp [h1]
    · by_cases h2 : d = pb
      · simp [h2]
      · have h3 : C.partner d ≠ pa := fun h => hda (hinj hdf ha h)
        have h4 : C.partner d ≠ pb := fun h => hdb (hinj hdf hb h)
        simp [h1, h2, h3, h4, C.cusps_partner d hdf]
  · intro d hd
    obtain ⟨hdb, hda, hdf⟩ := hmem.1 hd
    simp only [cusps', partner']
    by_cases h : d = pa ∨ d = pb
    · have hpos := hopen (hopen' hd h)
      have hA := C.odd_cusps a ha
      have hB := C.odd_cusps b hb
      have hcast : Odd nw ↔ Odd ((C.cusps a : ℤ) + C.cusps b + e) := by
        rw [← Int.odd_coe_nat nw, hnw, Int.toNat_of_nonneg (by omega)]
      have hsum : Odd nw ↔ (right pa ↔ right pb) := by
        rw [hcast, Int.odd_add, Int.odd_add, Int.odd_coe_nat, Int.even_coe_nat,
          ← Nat.not_odd_iff_even, hA, hB, ← Int.not_odd_iff_even, hodd, ← hpa, ← hpb]
        by_cases h1 : right a <;> by_cases h2 : right b <;> by_cases h3 : right pa <;>
          by_cases h4 : right pb <;> simp [h1, h2, h3, h4]
      rw [if_pos h, hsum]
      rcases h with h | h
      · rw [if_pos h, h]
      · rw [if_neg fun e => hab (hinj ha hb (e.symm.trans h)), if_pos h, h]
        exact ⟨fun h' => ⟨h'.2, h'.1⟩, fun h' => ⟨h'.2, h'.1⟩⟩
    · rw [not_or] at h
      rw [if_neg (not_or.2 h), if_neg h.1, if_neg h.2]
      exact C.odd_cusps d hdf
  · intro d hd h0 hr
    obtain ⟨hdb, hda, hdf⟩ := hmem.1 hd
    simp only [cusps', partner'] at h0 ⊢
    by_cases h : d = pa ∨ d = pb
    · have := hopen (hopen' hd h)
      rw [if_pos h] at h0
      omega
    · rw [if_neg h] at h0
      rw [not_or] at h
      rw [if_neg h.1, if_neg h.2]
      exact C.idx_lt d hdf h0 hr
  · -- the budget
    have hbe : b ∈ free.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
    have hsum₀ : ∑ d ∈ free, C.cusps d =
        C.cusps a + (C.cusps b + ∑ d ∈ (free.erase a).erase b, C.cusps d) := by
      rw [Finset.add_sum_erase _ _ hbe, Finset.add_sum_erase _ _ ha]
    show ((∑ d ∈ (free.erase a).erase b, cusps' d +
      4 * (if C.partner a = b then insert (C.name b) C.closed else C.closed).card : ℕ) : ℤ) ≤
        ((∑ d ∈ free, C.cusps d + 4 * C.closed.card : ℕ) : ℤ) + 2 * e
    by_cases h : C.partner a = b
    · have hcl := hclosed h
      have hsame : ∑ d ∈ (free.erase a).erase b, cusps' d =
          ∑ d ∈ (free.erase a).erase b, C.cusps d :=
        Finset.sum_congr rfl fun d hd => if_neg fun hd' => hopen' hd hd' h
      have hcb : C.cusps b = C.cusps a := by rw [← h, C.cusps_partner a ha]
      rw [if_pos h, hsame, hsum₀, hcb]
      have := Finset.card_insert_le (C.name b) C.closed
      omega
    · have hne : pa ≠ pb := fun e' => hab (hinj ha hb e')
      have hpa' : pa ∈ (free.erase a).erase b := hmem.2 ⟨h, C.partner_ne a ha, hpam⟩
      have hpb' : pb ∈ ((free.erase a).erase b).erase pa :=
        Finset.mem_erase.2 ⟨hne.symm, hmem.2 ⟨C.partner_ne b hb,
          fun e => h (by rw [← e]; exact hppb), hpbm⟩⟩
      have e1 : ∀ f : α → ℕ, ∑ d ∈ (free.erase a).erase b, f d =
          f pa + (f pb + ∑ d ∈ (((free.erase a).erase b).erase pa).erase pb, f d) := fun f => by
        rw [Finset.add_sum_erase _ _ hpb', Finset.add_sum_erase _ _ hpa']
      have hsame : ∑ d ∈ (((free.erase a).erase b).erase pa).erase pb, cusps' d =
          ∑ d ∈ (((free.erase a).erase b).erase pa).erase pb, C.cusps d :=
        Finset.sum_congr rfl fun d hd => by
          simp only [Finset.mem_erase] at hd
          exact if_neg (not_or.2 ⟨hd.2.1, hd.1⟩)
      have hpos := hopen h
      have hca : C.cusps pa = C.cusps a := C.cusps_partner a ha
      have hcb : C.cusps pb = C.cusps b := C.cusps_partner b hb
      rw [if_neg h, hsum₀, e1, e1, hsame, hca, hcb]
      simp only [cusps', true_or, or_true, if_true, hnw]
      omega
  · intro d hd
    simp only [cusps']
    split_ifs with h
    · exact Or.inr (by have := hopen (hopen' hd h); omega)
    · exact Or.inl le_rfl

end Chains

end FrontBound

end KhovanovB
