/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Ring
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimPattern

/-!
# The triangles of a slot make an annulus

The four triangles of a slot on the page of a coupon meet as those of the standard annulus.  On the
two sheets of the double of a segment with one slot they make two annuli that meet in their outer
circle.

## Main results

* `FurtherTheorems.GraphHQFT.tri_eq_tri_iff`: the triangles of a slot.
* `FurtherTheorems.GraphHQFT.doubleTri_eq_doubleTri_iff`: the double of one slot.
-/

open Set Function
open FieldTheoryResults.PinchCollar
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex weight)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.CutExterior (cellKind slotVertex cellCorner)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem ringWeight_cellCorner (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) (l : Fin 3) :
    ringWeight m q (cellCorner m l) = q l := by
  fin_cases m <;> fin_cases l <;> rfl

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n) (j : Fin s.size)

/-- The weights of a point of a triangle of a slot. -/
theorem weight_cell (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) (v : Vertex n) :
    weight (turnedRow n) (number n (s.index (j, cellKind m))) q v =
      ∑ i, if slotVertex (s.slot j) i = v then ringWeight m q i else 0 := by
  simp only [Model.weight, s.turnedRow_index, Fin.sum_univ_three, Fin.sum_univ_four]
  fin_cases m <;> simp [cellKind, Segment.cellCorners, slotVertex, ringWeight] <;> congr

theorem weight_slotVertex (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) (i : Fin 4) :
    weight (turnedRow n) (number n (s.index (j, cellKind m))) q (slotVertex (s.slot j) i) =
      ringWeight m q i := by
  have h : Injective (slotVertex (s.slot j)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | simp [slotVertex] at h
  simp [weight_cell, h.eq_iff]

/-- The halves of the gaps at the two sides of a slot meet in the bottom and the top only. -/
theorem half_eq_zero {b b' : Bool} {q q' : stdSimplex ℝ (Fin 3)} (hb : b ≠ b')
    (e : (turnedLayering w).tri 0 (number n (s.index (j, .inr b))) q =
      (turnedLayering w).tri 0 (number n (s.index (j, .inr b'))) q') : q 0 = 0 ∨ q 2 = 0 := by
  by_contra! H
  obtain ⟨c, hc⟩ := eq_gap_of_tri_eq w e ((q.2.1 0).lt_of_ne' H.1) ((q.2.1 2).lt_of_ne' H.2)
  have := congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective hc))
  cases b <;> cases b' <;> simp [Segment.gapOf, Fin.ext_iff] at this hb

/-- **The triangles of a slot meet as those of the standard annulus.** -/
theorem tri_eq_tri_iff {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)} :
    (turnedLayering w).tri 0 (number n (s.index (j, cellKind m))) q =
      (turnedLayering w).tri 0 (number n (s.index (j, cellKind m'))) q' ↔
        ring m q = ring m' q' := by
  rw [ring_eq_ring_iff_weight]
  constructor
  · intro h
    have hr : ringWeight m q = ringWeight m' q' := funext fun i => by
      rw [← weight_slotVertex s j, ← weight_slotVertex s j, turnedWeight_eq_of_tri_eq w h]
    refine ⟨hr, ?_⟩
    rintro rfl
    have hq := Model.sum_simplex q
    have hslot : ∀ {q q' : stdSimplex ℝ (Fin 3)}, q 0 = 0 →
        (turnedLayering w).tri 0 (number n (s.index (j, .inl false))) q =
          (turnedLayering w).tri 0 (number n (s.index (j, .inl true))) q' → q 1 = 0 ∨ q 2 = 0 := by
      intro q q' h0 e
      by_contra! H
      exact tri_slot_ne w _ h0 ((q.2.1 1).lt_of_ne' H.1) ((q.2.1 2).lt_of_ne' H.2) e
    fin_cases m
    · have h1 : q 1 = 0 := congrFun hr 1
      rcases half_eq_zero w s j (by decide) h with h | h
      exacts [⟨3, show q 2 = 1 by linarith⟩, ⟨0, show q 0 = 1 by linarith⟩]
    · have h2 : q 2 = 0 := congrFun hr 3
      have e₁ : q 0 = q' 1 := congrFun hr 1
      have e₂ : q 1 = q' 2 := congrFun hr 2
      rcases hslot (congrFun hr 0).symm h.symm with h | h
      exacts [⟨2, show q 1 = 1 by linarith⟩, ⟨1, show q 0 = 1 by linarith⟩]
    · have h0 : q 0 = 0 := congrFun hr 0
      rcases hslot h0 h with h | h
      exacts [⟨2, show q 2 = 1 by linarith⟩, ⟨1, show q 1 = 1 by linarith⟩]
    · have h1 : q 1 = 0 := (congrFun hr 2)
      rcases half_eq_zero w s j (by decide) h with h | h
      exacts [⟨3, show q 2 = 1 by linarith⟩, ⟨0, show q 0 = 1 by linarith⟩]
  · rintro ⟨hr, hv⟩
    by_cases hm : m = m'
    · subst hm
      obtain rfl : q = q' := stdSimplex.ext (funext fun l => by
        rw [← ringWeight_cellCorner m, ← ringWeight_cellCorner m, hr])
      rfl
    have key : (ringWeight m q 0 = 0 ∨ ringWeight m q 3 = 0) ∧
        (ringWeight m q 1 = 0 ∨ ringWeight m q 2 = 0) := by
      have h := ringWeight_nonneg m q
      have hs := sum_ringWeight m q
      have ho := ringWeight_opposite m q
      have ho' := ringWeight_opposite m' q'
      rw [← hr] at ho'
      by_cases hm' : m' = m.rev
      · obtain ⟨i, hi⟩ := hv hm'
        have h₀ := h 0
        have h₁ := h 1
        have h₂ := h 2
        have h₃ := h 3
        match i with
        | 0 => exact ⟨.inr (by linarith), .inl (by linarith)⟩
        | 1 => exact ⟨.inr (by linarith), .inr (by linarith)⟩
        | 2 => exact ⟨.inr (by linarith), .inl (by linarith)⟩
        | 3 => exact ⟨.inl (by linarith), .inl (by linarith)⟩
      · revert ho ho'
        generalize ringWeight m q = u
        fin_cases m <;> fin_cases m' <;> intro ho ho' <;>
          first
            | exact absurd rfl hm
            | exact absurd rfl hm'
            | exact ⟨.inl ho, .inl ho'⟩
            | exact ⟨.inl ho, .inr ho'⟩
            | exact ⟨.inr ho, .inl ho'⟩
            | exact ⟨.inr ho, .inr ho'⟩
            | exact ⟨.inl ho', .inl ho⟩
            | exact ⟨.inl ho', .inr ho⟩
            | exact ⟨.inr ho', .inl ho⟩
            | exact ⟨.inr ho', .inr ho⟩
    have hgap : ∀ {m : Fin 4} {q : stdSimplex ℝ (Fin 3)}, ringWeight m q 0 = 0 ∨
        ringWeight m q 3 = 0 → ∀ g b, s.index (j, cellKind m) = .inr (.inl (g, b)) →
          q 0 = 0 ∨ q 2 = 0 := by
      intro m q h g b hg
      fin_cases m
      exacts [h, (nomatch hg), (nomatch hg), h]
    refine tri_eq_of_turnedWeight_eq w (hgap key.1) (hgap (by rw [← hr]; exact key.1)) ?_ ?_
    · intro k
      by_cases hk : k = s.slot j
      · subst hk
        exact key.2.imp (weight_slotVertex s j m q 1).trans (weight_slotVertex s j m q 2).trans
      · left
        rw [weight_cell]
        simp [Fin.sum_univ_four, slotVertex, Ne.symm hk]
    · funext v
      rw [weight_cell, weight_cell, hr]

/-- The edge of a segment with one slot is the outer circle of the annulus. -/
theorem gauge_eq_one_iff (hs : s.size = 1) (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    s.gauge (s.coord ((turnedLayering w).tri 0 (number n (s.index (j, cellKind m))) q)) = 1 ↔
      ringHeight m q = 1 := by
  have hq := sum_ringWeight m q
  have h₁ := ringWeight_nonneg m q 1
  have h₂ := ringWeight_nonneg m q 2
  simp only [ringHeight]
  constructor
  · intro h
    by_contra hh
    refine (s.gauge_lt_one_of_end w j ?_).ne h
    rw [← show slotVertex (s.slot j) 1 = .leftEnd (s.slot j) from rfl,
      ← show slotVertex (s.slot j) 2 = .rightEnd (s.slot j) from rfl, weight_slotVertex,
      weight_slotVertex]
    by_contra! H
    exact hh (by linarith [H.1, H.2])
  · intro h
    have h₁ : ringWeight m q 1 = 0 := by linarith
    have h₂ : ringWeight m q 2 = 0 := by linarith
    have hb : ∀ b, q 1 = 0 → s.gauge (s.coord
        ((turnedLayering w).tri 0 (number n (s.index (j, .inr b))) q)) = 1 := by
      intro b hq
      obtain ⟨u, rfl⟩ := stdSimplex.exists_map_succAbove_eq 1 q hq
      have := s.doubleTri_edge w (d := ((j, .inr b), false)) (d' := ((j, .inr b), true)) (p := 1)
        (p' := 1) (by
          have := j.isLt
          have hj : (j : ℕ) = 0 := by omega
          cases b <;> simp [Segment.glueEdge, Segment.across, hj, hs]) u
      exact (s.sheet_eq_iff.1 this).2.resolve_left Bool.false_ne_true
    have key : ∀ {m}, 0 ≠ Fin.rev m → ringWeight m q = ringWeight 0 q → q 1 = 0 →
        s.gauge (s.coord ((turnedLayering w).tri 0
          (number n (s.index (j, cellKind m))) q)) = 1 := by
      intro m hm hw h1
      rw [(tri_eq_tri_iff w s j).2 (ring_eq_ring_iff_weight.2 ⟨hw, fun h => absurd h hm⟩)]
      exact hb false h1
    fin_cases m
    · exact hb false h₁
    · have h₁ : q 0 = 0 := h₁
      have h₂ : q 1 = 0 := h₂
      exact key (by decide) (by simp [ringWeight, h₁, h₂]) h₂
    · have h₁ : q 1 = 0 := h₁
      have h₂ : q 2 = 0 := h₂
      exact key (by decide) (by simp [ringWeight, h₁, h₂]) h₁
    · exact hb true h₂

/-- **The triangles of the double of one slot** make two annuli with one outer circle. -/
theorem doubleTri_eq_doubleTri_iff (hs : s.size = 1) {m m' : Fin 4} {e e' : Bool}
    {q q' : stdSimplex ℝ (Fin 3)} :
    s.doubleTri w ((j, cellKind m), e) q = s.doubleTri w ((j, cellKind m'), e') q' ↔
      ring m q = ring m' q' ∧ (e = e' ∨ ringHeight m q = 1) := by
  rw [← gauge_eq_one_iff w s j hs, ← tri_eq_tri_iff w s j]
  exact s.sheet_eq_iff.trans (and_congr_left' Subtype.ext_iff)

end FurtherTheorems.GraphHQFT

end
