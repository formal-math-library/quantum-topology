/-
Where three segments of a resolution meet, and how they turn.
-/
import Canon.LinkPoly.FoamEvaluation.Resolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderOrientation
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRename

/-!
# Trivalent points of resolutions

Three segments of a resolution meet only at an inner point of a ladder, where they lead to three
given points of the ladder in one cyclic order in all diagrams.

* `FloerLinks.SmallMove.ladderAround`: the three points.
* `FloerLinks.SmallMove.exists_inner_of_three`: three segments meet only there.
* `FloerLinks.SmallMove.turnsLeft_around_iff`: the orders agree in two diagrams.
-/

noncomputable section

open GlFoam

namespace FloerLinks.SmallMove

/-- The points of a ladder to which the segments at its inner point `k` lead, against the
clock. -/
def ladderAround (k : Fin 8) : Fin 3 → Fin 8 :=
  ![![0, 5, 7], ![1, 6, 4], ![2, 7, 5], ![3, 4, 6]] (Fin.ofNat 4 k.val)

/-- Every segment of a ladder at an inner point leads to one of the three. -/
theorem exists_around {k : Fin 8} (hk : 4 ≤ k) (i : Fin 8) :
    (ladderSource i = k → ∃ j, ladderTarget i = ladderAround k j) ∧
      (ladderTarget i = k → ∃ j, ladderSource i = ladderAround k j) := by
  revert hk
  revert k i
  decide

variable (D : DrawnDiagram)

/-- The three turn against the clock. -/
theorem turnsLeft_around (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k) :
    TurnsLeft (D.node c (ladderAround k 0) - D.node c k) (D.node c (ladderAround k 1) - D.node c k)
      (D.node c (ladderAround k 2) - D.node c k) := by
  fin_cases k <;>
    first
      | exact absurd hk (by decide)
      | exact D.turnsLeft_node_four c
      | exact D.turnsLeft_node_five c
      | exact D.turnsLeft_node_six c
      | exact D.turnsLeft_node_seven c

/-- Three vectors that turn alike do so in every order. -/
theorem turnsLeft_perm_iff {v w : Fin 3 → ℝ × ℝ} (hv : TurnsLeft (v 0) (v 1) (v 2))
    (hw : TurnsLeft (w 0) (w 1) (w 2)) {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) :
    TurnsLeft (v i) (v j) (v l) ↔ TurnsLeft (w i) (w j) (w l) := by
  have even : ∀ u : Fin 3 → ℝ × ℝ, TurnsLeft (u 0) (u 1) (u 2) →
      (TurnsLeft (u 1) (u 2) (u 0) ∧ TurnsLeft (u 2) (u 0) (u 1)) ∧
        ¬ TurnsLeft (u 0) (u 2) (u 1) ∧ ¬ TurnsLeft (u 1) (u 0) (u 2) ∧
          ¬ TurnsLeft (u 2) (u 1) (u 0) := fun u h => by
    have h₁ := (turnsLeft_rotate _ _ _).2 h
    have h₂ := (turnsLeft_rotate _ _ _).2 h₁
    exact ⟨⟨h₁, h₂⟩, h.not_swap, h₁.not_swap, h₂.not_swap⟩
  obtain ⟨⟨v₁, v₂⟩, v₃, v₄, v₅⟩ := even v hv
  obtain ⟨⟨w₁, w₂⟩, w₃, w₄, w₅⟩ := even w hw
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (fin_cases l <;>
          first
            | exact absurd rfl hjl
            | exact absurd rfl hli
            | exact iff_of_true ‹_› ‹_›
            | exact iff_of_false ‹_› ‹_›)

/-- The orders at corresponding inner points of two diagrams agree. -/
theorem turnsLeft_around_iff (D' : DrawnDiagram) (c : Fin D.numCrossings)
    (c' : Fin D'.numCrossings) {k : Fin 8} (hk : 4 ≤ k) {i j l : Fin 3} (hij : i ≠ j)
    (hjl : j ≠ l) (hli : l ≠ i) :
    TurnsLeft (D.node c (ladderAround k i) - D.node c k) (D.node c (ladderAround k j) - D.node c k)
        (D.node c (ladderAround k l) - D.node c k) ↔
      TurnsLeft (D'.node c' (ladderAround k i) - D'.node c' k)
        (D'.node c' (ladderAround k j) - D'.node c' k)
        (D'.node c' (ladderAround k l) - D'.node c' k) :=
  turnsLeft_perm_iff (v := fun i => D.node c (ladderAround k i) - D.node c k)
    (w := fun i => D'.node c' (ladderAround k i) - D'.node c' k)
    (turnsLeft_around D c hk) (turnsLeft_around D' c' hk) hij hjl hli

open Classical in
/-- Three segments of a resolution meet only at an inner point of a ladder. -/
theorem exists_inner_of_three (r : D.State) (p : ℝ × ℝ) {a b e : (D.resolution r).SegmentsAt p}
    (hab : a ≠ b) (hbe : b ≠ e) (hea : e ≠ a) :
    ∃ c, ∃ k : Fin 8, 4 ≤ k ∧ D.node c k = p := by
  by_contra h
  simp only [not_exists, not_and] at h
  have hend : ∀ f : D.Piece → ℝ × ℝ,
      (Finset.univ.filter fun i => f (D.pieceAt r i) = p).card =
        D.endWeight r f (fun n => min n 1) p := by
    intro f
    rw [Finset.card_filter, D.sum_pieceAt r fun x => if f x = p then 1 else 0]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : D.pieceThickness r x = 0
    · simp [hx]
    · simp [hx, Nat.min_eq_right (Nat.one_le_iff_ne_zero.2 hx)]
  obtain ⟨hh, ht⟩ := D.endWeight_outside r (g := fun n => min n 1) rfl h
  have hle : ∀ F : Fin D.numEdges → ℝ × ℝ, Function.Injective F →
      (∑ e, if F e = p then min (D.colour e) 1 else 0) ≤ 1 := fun F hF => by
    refine le_trans (Finset.sum_le_sum (g := fun e => if F e = p then 1 else 0) fun e _ => ?_) ?_
    · split_ifs <;> simp
    · rw [← Finset.card_filter, Finset.card_le_one]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun x hx y hy => hF (hx.trans hy.symm)
  have htinj : Function.Injective D.tail := fun x y hxy => by
    obtain ⟨z, hz, -⟩ := D.existsUnique_prev x
    exact (D.existsUnique_next z).unique hz.symm (hxy.symm.trans hz.symm)
  have h₁ := (hend D.pieceHead).trans hh ▸ hle D.head D.head_injective
  have h₂ := (hend D.pieceTail).trans ht ▸ hle D.tail htinj
  have h₃ : ({a.1, b.1, e.1} : Finset _).card ≤
      (Finset.univ.filter fun i => D.pieceHead (D.pieceAt r i) = p).card +
        (Finset.univ.filter fun i => D.pieceTail (D.pieceAt r i) = p).card := by
    refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_union.2 ((show (D.resolution r).head i = p ∨ (D.resolution r).tail i = p from
      ?_).imp (fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rcases hi with rfl | rfl | rfl
    exacts [a.2.symm, b.2.symm, e.2.symm]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at h₃
  · omega
  · simp [Subtype.val_inj, hbe]
  · simp [Subtype.val_inj, hab, hea.symm]

/-- At an inner point of a ladder a segment of a resolution leads to one of the three. -/
theorem exists_farEnd_eq_around (r : D.State) (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k)
    (a : (D.resolution r).SegmentsAt (D.node c k)) :
    ∃ j, (D.resolution r).farEnd a = D.node c (ladderAround k j) := by
  obtain ⟨i, hi⟩ := a
  unfold PlaneWeb.farEnd
  rcases hx : D.pieceAt r i with e | ⟨c', l⟩
  · rcases hi with hi | hi
    · exact absurd (show D.node c k = D.tail e by
        rw [← hi]; show D.pieceTail (D.pieceAt r i) = _; rw [hx]; rfl) (D.inner_ne_end c hk e).1
    · exact absurd (show D.node c k = D.head e by
        rw [← hi]; show D.pieceHead (D.pieceAt r i) = _; rw [hx]; rfl) (D.inner_ne_end c hk e).2
  · have ht : (D.resolution r).tail i = D.node c' (ladderSource l) := by
      show D.pieceTail (D.pieceAt r i) = _; rw [hx]; rfl
    have hh : (D.resolution r).head i = D.node c' (ladderTarget l) := by
      show D.pieceHead (D.pieceAt r i) = _; rw [hx]; rfl
    simp only
    split_ifs with hs
    · obtain ⟨rfl, hkl⟩ := D.inner_inj hk (hs.symm.trans ht)
      obtain ⟨j, hj⟩ := (exists_around hk l).1 hkl.symm
      exact ⟨j, by rw [hh, hj]⟩
    · obtain ⟨rfl, hkl⟩ := D.inner_inj hk ((hi.resolve_left hs).symm.trans hh)
      obtain ⟨j, hj⟩ := (exists_around hk l).2 hkl.symm
      exact ⟨j, by rw [ht, hj]⟩

end FloerLinks.SmallMove
