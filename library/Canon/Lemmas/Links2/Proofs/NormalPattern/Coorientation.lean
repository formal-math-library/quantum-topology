import Canon.Lemmas.Links2.Proofs.NormalPattern.Pattern
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Vertex
import Canon.Published2.NormalSurface.TransverseOrientation

/-!
# Coorientations of patterns are transverse orientations

The proofs give a transverse orientation of the surface of a pattern by a sign mod 2 at each point,
one when the chosen side is that of the upper end of the edge. The official notion chooses the end.

## Main results

* `Published2.Links.NormalPattern.isCoorientation_iff`: the two notions agree;
  `Published2.Links.NormalPattern.exists_isUpward` and
  `Published2.Links.NormalPattern.exists_isUpward_of_mem`: every choice of signs is a choice of ends
  and conversely.
-/

open Finset Canon.TetraComplex

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V}

/-- The sign `t x` is one exactly at the points `x` at which `c x` is the upper end of the edge. -/
def IsUpward (P : K.Pattern) (t : Finset V × ℤ → ZMod 2) (c : Finset V × ℤ → V) : Prop :=
  ∀ x ∈ P.pts, c x ∈ x.1 ∧ (t x = 1 ↔ ∀ a ∈ x.1, a ≤ c x)

/-- Signs at the points of a pattern choose an end of the edge at each point. -/
theorem exists_isUpward [Nonempty V] (P : K.Pattern) (t : Finset V × ℤ → ZMod 2) :
    ∃ c, IsUpward P t c := by
  classical
  refine ⟨fun x => if h : x.1.Nonempty then if t x = 1 then x.1.max' h else x.1.min' h
    else Classical.arbitrary V, fun x hx => ?_⟩
  have h2 := P.card_fst hx
  have h : x.1.Nonempty := card_pos.1 (by omega)
  have hlt := x.1.min'_lt_max'_of_card (by omega)
  simp only [h, dite_true]
  by_cases ht : t x = 1
  · rw [if_pos ht]
    exact ⟨x.1.max'_mem h, iff_of_true ht fun a ha => x.1.le_max' a ha⟩
  · rw [if_neg ht]
    exact ⟨x.1.min'_mem h, iff_of_false ht fun hm => (hm _ (x.1.max'_mem h)).not_gt hlt⟩

/-- A choice of an end of the edge at each point of a pattern is given by signs. -/
theorem exists_isUpward_of_mem (P : K.Pattern) {c : Finset V × ℤ → V}
    (hc : ∀ x ∈ P.pts, c x ∈ x.1) : ∃ t, IsUpward P t c := by
  classical
  refine ⟨fun x => if ∀ a ∈ x.1, a ≤ c x then 1 else 0, fun x hx => ⟨hc x hx, ?_⟩⟩
  by_cases h : ∀ a ∈ x.1, a ≤ c x <;> simp [h]

/-- On an edge with ends `v` and `p` the sign is determined by the order of the ends and by the
chosen end. -/
theorem sign_eq {x : Finset V × ℤ} {t : ZMod 2} {c v p : V} (hvp : v ≠ p) (hx : x.1 = {v, p})
    (hc : c ∈ x.1) (ht : t = 1 ↔ ∀ a ∈ x.1, a ≤ c) :
    t = (if c = v then 0 else 1) + if v < p then 0 else 1 := by
  have two : ∀ t s : ZMod 2, (t = 1 ↔ s = 1) → t = s := by decide
  refine two _ _ (ht.trans ?_)
  simp only [hx, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hc ⊢
  rcases hc with rfl | rfl <;> rcases hvp.lt_or_gt with h | h <;>
    simp [h, h.le, h.not_ge, h.not_gt, hvp.symm]

/-- How many ends of the side `{a, b}` of a triangle lie below its opposite corner. -/
theorem descent_eq {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    descent {a, b, c} {a, b} = (if a < c then 1 else 0) + if b < c then 1 else 0 := by
  have h : ({a, b, c} : Finset V) \ {a, b} = {c} := by
    ext x
    by_cases hx : x = c
    · subst hx
      simp [hac.symm, hbc.symm]
    · simp only [mem_sdiff, mem_insert, mem_singleton, hx, or_false, iff_false]
      tauto
  rw [descent, h, sum_singleton, sum_pair hab]

/-- The condition on coorientations along one arc, in terms of the chosen ends. -/
theorem sign_add_eq_one_iff {P : K.Pattern} {t : Finset V × ℤ → ZMod 2} {c : Finset V × ℤ → V}
    (h : IsUpward P t c) {F : Finset V} {x : Finset V × ℤ} (hi : P.IsIncidence F x) :
    t x + descent F x.1 + (t (P.partner F x) + descent F (P.partner F x).1) = 1 ↔
      ((P.partner F x).1 ≠ x.1 → ∀ v ∈ x.1, v ∈ (P.partner F x).1 →
        (c x = v ↔ c (P.partner F x) = v)) ∧
      ((P.partner F x).1 = x.1 → c (P.partner F x) ≠ c x) := by
  have hx := h x hi.2.1
  have hy := h _ hi.partner.2.1
  have hx2 := P.card_fst hi.2.1
  have hy2 := P.card_fst hi.partner.2.1
  have hyF := hi.partner.2.2
  generalize P.partner F x = y at *
  by_cases he : y.1 = x.1
  · obtain ⟨v, p, hvp, hxe⟩ := card_eq_two.1 hx2
    have h₁ := sign_eq hvp hxe hx.1 hx.2
    have h₂ := sign_eq hvp (he.trans hxe) hy.1 hy.2
    have hx' := hx.1
    have hy' := hy.1
    rw [hxe, mem_insert, mem_singleton] at hx'
    rw [he, hxe, mem_insert, mem_singleton] at hy'
    rw [he, h₁, h₂]
    generalize descent F x.1 = d, (if v < p then 0 else 1 : ZMod 2) = s
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;>
      simp only [hx', hy', hvp, hvp.symm, if_true, if_false, ne_eq, not_true, not_false_eq_true,
        true_imp_iff, false_imp_iff, true_and, iff_true, iff_false] <;> revert d s <;> decide
  · obtain ⟨a, b, d, hab, had, hbd, hF, hxe, hye⟩ :=
      exists_corner (card_of_mem_triangles hi.1) hi.2.2 hx2 hyF hy2 (Ne.symm he)
    have h₁ := sign_eq hab hxe hx.1 hx.2
    have h₂ := sign_eq had hye hy.1 hy.2
    have hv : (∀ v ∈ x.1, v ∈ y.1 → (c x = v ↔ c y = v)) ↔ (c x = a ↔ c y = a) := by
      rw [hxe, hye]
      refine ⟨fun H => H a (by simp) (by simp), fun H v hv hv' => ?_⟩
      simp only [mem_insert, mem_singleton] at hv hv'
      obtain rfl | rfl := hv
      · exact H
      · exact absurd hv' (by simp [hab.symm, hbd])
    have hF' : ({a, b, d} : Finset V) = {a, d, b} := by rw [pair_comm b d]
    have hdb : (if d < b then 1 else 0 : ZMod 2) = if b < d then 0 else 1 := by
      rcases hbd.lt_or_gt with h | h <;> simp [h, h.not_gt]
    simp only [he, ne_eq, not_false_eq_true, true_imp_iff, false_imp_iff, and_true, hv]
    rw [h₁, h₂, hxe, hye, hF, descent_eq hab had hbd, hF', descent_eq had hab hbd.symm, hdb]
    by_cases hxa : c x = a <;> by_cases hya : c y = a <;> by_cases h₁ : a < b <;>
      by_cases h₂ : a < d <;> by_cases h₃ : b < d <;>
      simp only [hxa, hya, h₁, h₂, h₃, if_true, if_false, iff_true, iff_false] <;> decide

/-- **Transverse orientations agree.** Signs at the points of a pattern are a coorientation in the
sense of the proofs exactly when the ends that they choose are a transverse orientation. -/
theorem isCoorientation_iff {P : K.Pattern} {t : Finset V × ℤ → ZMod 2} {c : Finset V × ℤ → V}
    (h : IsUpward P t c) :
    P.IsCoorientation t ↔ NormalSurface.IsTransverseOrientation (toArcPattern P) c := by
  constructor
  · intro ht
    refine ⟨fun x hx => (h x hx).1, fun F x v hx hne hv hv' => ?_, fun F x hx he => ?_⟩ <;>
      have hi := isRimPoint_iff.1 hx <;> rw [partner_toArcPattern hi] at *
    · exact ((sign_add_eq_one_iff h hi).1 (ht F x hi)).1 hne v hv hv'
    · exact ((sign_add_eq_one_iff h hi).1 (ht F x hi)).2 he
  · intro hc F x hi
    refine (sign_add_eq_one_iff h hi).2 ⟨fun hne v hv hv' => ?_, fun he => ?_⟩ <;>
      have hx := isRimPoint_iff.2 hi <;> rw [← partner_toArcPattern hi] at *
    · exact hc.corner F x v hx hne hv hv'
    · exact hc.returning F x hx he

end Published2.Links.NormalPattern
