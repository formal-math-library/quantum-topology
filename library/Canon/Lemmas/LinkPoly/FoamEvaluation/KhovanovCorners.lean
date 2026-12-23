/-
Corners of closed foams in Khovanov's sense.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovFoam

/-!
# The corners of a closed foam

In a closed foam every side lies along a regular edge, with one other side, which runs backwards,
or along a singular edge.  Turning around a vertex from triangle to triangle across regular edges
one goes from the singular edge that ends there to the one that starts there.

## Main results

* `KhovanovFoam.IsComplex.card_ending_eq_card_starting`: a set of corners at a vertex that is
  closed under passing regular edges has as many sides along the singular edge that ends there as
  along the one that starts there.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

theorem mem_sidesAlong {s s' : Fin T × Fin 3} :
    s' ∈ sidesAlong vertex s ↔ edge vertex s' = edge vertex s := by
  simp [sidesAlong]

theorem sidesAlong_congr {s s' : Fin T × Fin 3} (he : edge vertex s' = edge vertex s) :
    sidesAlong vertex s' = sidesAlong vertex s := by
  ext r
  rw [mem_sidesAlong, mem_sidesAlong, he]

theorem isBinding_congr {s s' : Fin T × Fin 3} (he : edge vertex s' = edge vertex s) :
    IsBinding vertex s' ↔ IsBinding vertex s := by
  rw [IsBinding, IsBinding, sidesAlong_congr he]

theorem isRegular_congr {s s' : Fin T × Fin 3} (he : edge vertex s' = edge vertex s) :
    IsRegular vertex s' ↔ IsRegular vertex s := by
  rw [Triangulation.IsRegular, Triangulation.IsRegular, sidesAlong_congr he]

/-- The other side along a regular edge. -/
noncomputable def opposite (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (s : Fin T × Fin 3) :
    Fin T × Fin 3 :=
  open Classical in if h : ∃ s', s' ≠ s ∧ edge vertex s' = edge vertex s then h.choose else s

theorem opposite_spec {s : Fin T × Fin 3} (hs : IsRegular vertex s) :
    opposite vertex s ≠ s ∧ edge vertex (opposite vertex s) = edge vertex s ∧
      ∀ r, edge vertex r = edge vertex s → r = s ∨ r = opposite vertex s := by
  classical
  have hex : ∃ s', s' ≠ s ∧ edge vertex s' = edge vertex s := by
    obtain ⟨s', hs', hne⟩ := Finset.exists_mem_ne (s := sidesAlong vertex s)
      (by rw [Triangulation.IsRegular] at hs; omega) s
    exact ⟨s', hne, mem_sidesAlong.1 hs'⟩
  have hsp := hex.choose_spec
  rw [opposite, dif_pos hex]
  refine ⟨hsp.1, hsp.2, fun r hr => ?_⟩
  by_contra hcon
  push Not at hcon
  have : ({s, hex.choose, r} : Finset (Fin T × Fin 3)).card ≤ (sidesAlong vertex s).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_sidesAlong.2 rfl
    · exact mem_sidesAlong.2 hsp.2
    · exact mem_sidesAlong.2 hr
  rw [hs, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at this
  · omega
  · simpa using fun e => hcon.2 e.symm
  · simpa [not_or] using ⟨hsp.1.symm, fun e => hcon.1 e.symm⟩

theorem opposite_opposite {s : Fin T × Fin 3} (hs : IsRegular vertex s) :
    opposite vertex (opposite vertex s) = s := by
  obtain ⟨h1, h2, h3⟩ := opposite_spec hs
  obtain ⟨h4, h5, -⟩ := opposite_spec ((isRegular_congr h2).2 hs)
  exact (h3 _ (h5.trans h2)).resolve_right h4

namespace IsComplex

variable (h : IsComplex vertex)
include h

theorem tail_ne_head (s : Fin T × Fin 3) : tail vertex s ≠ head vertex s := by
  intro e
  have := (h.affineIndependent s.1).injective e
  revert this
  generalize s.2 = k
  revert k
  decide

theorem tail_opposite {s : Fin T × Fin 3} (hs : IsRegular vertex s) :
    tail vertex (opposite vertex s) = head vertex s :=
  h.regular_opposite s _ (opposite_spec hs).1.symm (opposite_spec hs).2.1 hs

theorem head_opposite {s : Fin T × Fin 3} (hs : IsRegular vertex s) :
    head vertex (opposite vertex s) = tail vertex s := by
  have := h.tail_opposite ((isRegular_congr (opposite_spec hs).2.1).2 hs)
  rw [opposite_opposite hs] at this
  exact this.symm

theorem head_eq_of_isBinding {s s' : Fin T × Fin 3} (he : edge vertex s' = edge vertex s)
    (hs : IsBinding vertex s) : head vertex s' = head vertex s := by
  have h1 := h.singular_parallel s s' he hs
  rw [edge, edge, h1, Sym2.congr_right] at he
  exact he

theorem isRegular_or_isBinding (hc : ∀ s, ¬ IsBoundary vertex s) (s : Fin T × Fin 3) :
    IsRegular vertex s ∨ IsBinding vertex s := by
  have h1 := h.sides_le s
  have h2 : (sidesAlong vertex s).card ≠ 1 := hc s
  have h3 : 0 < (sidesAlong vertex s).card := Finset.card_pos.2 ⟨s, mem_sidesAlong.2 rfl⟩
  rw [Triangulation.IsRegular, IsBinding]
  omega

open Classical in
/-- A set of corners at a vertex, given by their sides that end there, that is closed under
passing regular edges has as many sides along singular edges that end there as along singular
edges that start there. -/
theorem card_ending_eq_card_starting (hc : ∀ s, ¬ IsBoundary vertex s)
    (S : Finset (Fin T × Fin 3))
    (hS : ∀ s, IsRegular vertex (s.1, s.2 + 1) →
      (s ∈ S ↔ opposite vertex (s.1, s.2 + 1) ∈ S)) :
    (S.filter fun s => IsBinding vertex s).card =
      (S.filter fun s => IsBinding vertex (s.1, s.2 + 1)).card := by
  have hreg : ∀ s, ¬ IsBinding vertex s ↔ IsRegular vertex s := fun s => by
    rcases h.isRegular_or_isBinding hc s with hs | hs
    · exact ⟨fun _ => hs, fun _ hb => by
        rw [Triangulation.IsRegular] at hs
        rw [IsBinding] at hb
        omega⟩
    · exact ⟨fun hn => absurd hs hn, fun hr => by
        rw [Triangulation.IsRegular] at hr
        rw [IsBinding] at hs
        omega⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun s => IsBinding vertex s)
  have h2 := Finset.card_filter_add_card_filter_not (s := S)
    (fun s => IsBinding vertex (s.1, s.2 + 1))
  have h3 : (S.filter fun s => ¬ IsBinding vertex (s.1, s.2 + 1)).card =
      (S.filter fun s => ¬ IsBinding vertex s).card := by
    refine Finset.card_bij' (fun s _ => opposite vertex (s.1, s.2 + 1))
      (fun s _ => ((opposite vertex s).1, (opposite vertex s).2 + 2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, hreg] at hs ⊢
      exact ⟨(hS s hs.2).1 hs.1, (isRegular_congr (opposite_spec hs.2).2.1).2 hs.2⟩
    · intro s hs
      simp only [Finset.mem_filter, hreg] at hs ⊢
      have e : ((opposite vertex s).1, (opposite vertex s).2 + 2 + 1) = opposite vertex s := by
        rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
      rw [hS _ (by simp only [e]; exact (isRegular_congr (opposite_spec hs.2).2.1).2 hs.2)]
      simp only [e, opposite_opposite hs.2]
      exact ⟨hs.1, (isRegular_congr (opposite_spec hs.2).2.1).2 hs.2⟩
    · intro s hs
      simp only [Finset.mem_filter, hreg] at hs
      simp only [opposite_opposite hs.2, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
    · intro s hs
      simp only [Finset.mem_filter, hreg] at hs
      simp only [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero, opposite_opposite hs.2]
  omega

end IsComplex

end KhovanovFoam
