/-
The turn around a binding of a foam in space is the right-hand one.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkDarts
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded
import Mathlib.Tactic.Linarith

/-!
# Turns in space

Seen from an end `v` of a binding, directed from `v` to its other end `w`, the turn is the one of
the right-hand rule about `w - v`, whichever way the binding runs.

* `GlFoam.not_rightHandOrder_up_down`: no order is right-handed both upwards and downwards.
* `GlFoam.Foam.exists_turn_of_rightHandOrder`: three successive turns at a binding whose facets
  follow each other by the right hand.
-/

namespace GlFoam

open Triangulation

/-- Three horizontal vectors are not met in the same cyclic order about an upward and about a
downward vertical direction. -/
theorem not_rightHandOrder_up_down {a b c : ℝ × ℝ} {α β γ α' β' γ' up down : ℝ} (hu : 0 < up)
    (hd : down < 0) (h : RightHandOrder ((0, 0), up) (a, α) (b, β) (c, γ)) :
    ¬ RightHandOrder ((0, 0), down) (a, α') (b, β') (c, γ') := by
  intro h'
  simp only [RightHandOrder, det3, zero_mul, sub_zero, zero_add] at h h'
  have pos : ∀ x : ℝ, 0 < up * x → 0 < x := fun x hx => (pos_iff_pos_of_mul_pos hx).1 hu
  have neg : ∀ x : ℝ, 0 < down * x → x < 0 := fun x hx => by nlinarith
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    linarith [pos _ h1, pos _ h2, neg _ h3, neg _ h4]

namespace Foam

variable {F : Foam ((ℝ × ℝ) × ℝ)}

/-- The point of a dart among the two ends of the thick side of its binding fixes which way it
turns. -/
theorem turn_flag_iff {α : Type} [DecidableEq α] {F : Foam α} {s : F.Side}
    (hs : IsThick F.vertex F.prev s) {d : F.Dart} (he : edge F.vertex d.1 = edge F.vertex s) :
    (d.2 = true ↔ ¬ IsThick F.vertex F.prev d.1) ↔
      dartPoint F.vertex d = head F.vertex s := by
  have hm : d.1 ∈ sidesAlong F.vertex s := mem_sidesAlong.2 he
  rw [(sidesAlong_of_binding hs.1).2.2.2] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  obtain ⟨a1, a2, a3, a4⟩ := ends_of_thick hs
  have hd := tail_ne_head s
  have k1 := not_isThick_prev hs
  have k2 := not_isThick_prev_prev hs
  unfold dartPoint
  rcases hm with hm | hm | hm <;> rw [hm] <;> cases hx : d.2 <;> simp_all

/-- Three successive turns at a binding at whose edge the facets follow each other by the right
hand. -/
theorem exists_turn_of_rightHandOrder {d : F.Dart} {v w : (ℝ × ℝ) × ℝ}
    (hb : IsBinding F.vertex d.1) (hp : dartPoint F.vertex d = v)
    (he : edge F.vertex d.1 = s(v, w))
    (hF : ∀ s, IsThick F.vertex F.prev s → edge F.vertex s = s(v, w) →
      RightHandOrder (tail F.vertex s - head F.vertex s)
        (F.vertex s.1 (s.2 + 2) - head F.vertex s)
        (F.vertex (F.prev s).1 ((F.prev s).2 + 2) - head F.vertex s)
        (F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2) - head F.vertex s)) :
    ∃ d1 d2 : F.Dart, TurnsTo F.vertex F.prev d d1 ∧ TurnsTo F.vertex F.prev d1 d2 ∧
      d1.1 ≠ d.1 ∧ d2.1 ≠ d.1 ∧ d2.1 ≠ d1.1 ∧
      (∀ e, TurnsTo F.vertex F.prev d e → e = d1) ∧
      RightHandOrder (w - v) (F.vertex d.1.1 (d.1.2 + 2) - v)
        (F.vertex d1.1.1 (d1.1.2 + 2) - v) (F.vertex d2.1.1 (d2.1.2 + 2) - v) := by
  classical
  obtain ⟨s, ⟨hs, hse⟩, -⟩ := existsUnique_thick hb
  have horder := hF s hs (hse.trans he)
  have key : ∀ s', edge F.vertex s' = edge F.vertex d.1 →
      ∃ e : F.Dart, e.1 = s' ∧ dartPoint F.vertex e = v := by
    intro s' hs'
    have hm : v ∈ edge F.vertex s' := by
      rw [hs', he]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hm with h1 | h1
    · exact ⟨(s', true), rfl, h1.symm⟩
    · exact ⟨(s', false), rfl, h1.symm⟩
  have hturn : ∀ x : F.Dart, dartPoint F.vertex x = v →
      edge F.vertex x.1 = edge F.vertex d.1 →
      ∃ y : F.Dart, TurnsTo F.vertex F.prev x y ∧ dartPoint F.vertex y = v ∧
        edge F.vertex y.1 = edge F.vertex d.1 ∧
        y.1 = (if v = head F.vertex s then F.prev x.1 else F.prev (F.prev x.1)) ∧
        ∀ z, TurnsTo F.vertex F.prev x z → z = y := by
    intro x hxp hxe
    have hbx : IsBinding F.vertex x.1 := by
      unfold IsBinding at *; rwa [sidesAlong_congr hxe]
    have e1 := (edge_prev hbx).trans hxe
    have e2 := (edge_prev (isBinding_prev hbx)).trans e1
    have hflag := turn_flag_iff hs (hxe.trans hse.symm)
    rw [hxp] at hflag
    by_cases hc : v = head F.vertex s
    · rw [if_pos hc]
      obtain ⟨y, hy, hyp⟩ := key _ e1
      refine ⟨y, ⟨hyp.trans hxp.symm, by rw [hy]; exact edge_prev hbx,
        fun _ => Or.inl ⟨hy, hflag.2 hc⟩, fun h => absurd hbx h⟩, hyp, hy ▸ e1, hy,
        fun z hz => ?_⟩
      have := turnsTo_binding hbx hz
      rw [if_pos (hflag.2 hc), ← hy] at this
      exact dart_ext this ((hz.1.trans hxp).trans hyp.symm)
    · rw [if_neg hc]
      have hnf : ¬ (x.2 = true ↔ ¬ IsThick F.vertex F.prev x.1) := fun h => hc (hflag.1 h)
      obtain ⟨y, hy, hyp⟩ := key _ e2
      refine ⟨y, ⟨hyp.trans hxp.symm, by rw [hy, e2, hxe],
        fun _ => Or.inr ⟨hy, by cases hx2 : x.2 <;> simp_all⟩, fun h => absurd hbx h⟩, hyp,
        hy ▸ e2, hy, fun z hz => ?_⟩
      have := turnsTo_binding hbx hz
      rw [if_neg hnf, ← hy] at this
      exact dart_ext this ((hz.1.trans hxp).trans hyp.symm)
  obtain ⟨d1, t1, p1, e1, f1, u1⟩ := hturn d hp rfl
  obtain ⟨d2, t2, -, -, f2, -⟩ := hturn d1 p1 e1
  obtain ⟨n1, n2, n3, hsides⟩ := sidesAlong_of_binding hs.1
  have h3 := (F.prev_of_binding s hs.1).2.2
  have hm : d.1 ∈ sidesAlong F.vertex s := mem_sidesAlong.2 hse.symm
  rw [hsides] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hends : (v = head F.vertex s ∧ w = tail F.vertex s) ∨
      (v = tail F.vertex s ∧ w = head F.vertex s) := by
    rcases Sym2.eq_iff.1 (hse.trans he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩
  refine ⟨d1, d2, t1, t2, ?_⟩
  rcases hends with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · rw [if_pos hv] at f1 f2
    rw [f1] at f2
    rcases hm with hd | hd | hd <;> rw [hd] at f1 f2 ⊢ <;> (try simp only [h3] at f1 f2) <;>
      rw [f1, f2]
    · exact ⟨n1, n2, n3, u1, by rw [hv, hw]; exact horder⟩
    · exact ⟨n3, n1.symm, n2.symm, u1, by rw [hv, hw]; exact horder.rotate⟩
    · exact ⟨n2.symm, n3.symm, n1, u1,
        by rw [hv, hw]; exact horder.rotate.rotate⟩
  · have hc : v ≠ head F.vertex s := fun e => tail_ne_head s (hv.symm.trans e)
    rw [if_neg hc] at f1 f2
    rw [f1] at f2
    have hrev := horder.reverse
    have h0 : w - v = -(tail F.vertex s - head F.vertex s) := by rw [hv, hw, neg_sub]
    have hx : ∀ x : (ℝ × ℝ) × ℝ,
        x - head F.vertex s - (tail F.vertex s - head F.vertex s) = x - v := fun x => by
      rw [hv, sub_sub_sub_cancel_right]
    rw [hx, hx, hx, ← h0] at hrev
    rcases hm with hd | hd | hd <;> rw [hd] at f1 f2 ⊢ <;> (try simp only [h3] at f1 f2) <;>
      rw [f1, f2]
    · exact ⟨n2, n1, n3.symm, u1, hrev⟩
    · exact ⟨n1.symm, n3, n2, u1, hrev.rotate.rotate⟩
    · exact ⟨n3.symm, n2.symm, n1.symm, u1, hrev.rotate⟩

end Foam

end GlFoam
