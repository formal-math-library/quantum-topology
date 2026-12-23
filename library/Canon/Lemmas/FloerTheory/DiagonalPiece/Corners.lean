/-
The arcs and corners of the reflected code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Code
import Canon.Lemmas.FloerTheory.DiagonalPiece.CellFaces

/-!
# Arcs and corners of the reflected code

The reflection takes an arc of the old code to an arc of the new one and reverses the circuits:
the image of the next corner is followed by the image of the corner.  At the old extra point the
image of a corner is the first corner in the piece of the cell that continues it.

## Main definitions

* `FloerTheory.DiagonalPiece.reflectCorner`: an old corner in the new code.

## Main statements

* `FloerTheory.DiagonalPiece.edge_reflectEnd`: reflected arcs.
* `FloerTheory.DiagonalPiece.faceNext_reflectCorner`: reflected circuits.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CodeGluing HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)}

/-- A corner of the old code in the new one. -/
def reflectCorner (p₀ : Fin m) (c : Fin m × ZMod 4) : Fin (m + 8) × ZMod 4 :=
  ((reflectEnd p₀ c).1, (reflectEnd p₀ c).2 - 1)

/-- At the old extra point the reflected corner is the first corner of a cell on the right. -/
theorem reflectCorner_point (i : ZMod 4) :
    reflectCorner p₀ (p₀, i) = (newPoint (sideCorner i).1, (sideCorner i).2) := by
  rw [reflectCorner, reflectEnd_point]
  rfl

/-- A reflected corner away from the old extra point. -/
theorem reflectCorner_old {p : Fin m} (hp : p ≠ p₀) (k : ZMod 4) :
    reflectCorner p₀ (p, k) = (oldPoint p, -k) := by
  simp [reflectCorner, reflectEnd_old hp]

/-- Different ends stay different. -/
theorem reflectEnd_injective : Function.Injective (reflectEnd p₀) := by
  intro a b h
  obtain ⟨p, j⟩ := a
  obtain ⟨q, k⟩ := b
  rcases eq_or_ne p p₀ with hp | hp <;> rcases eq_or_ne q p₀ with hq | hq
  · subst hp hq
    rw [reflectEnd_point, reflectEnd_point, Prod.mk.injEq] at h
    rw [sideTarget_injective (Prod.ext (newPoint_injective h.1) h.2)]
  · subst hp
    rw [reflectEnd_point, reflectEnd_old hq, Prod.mk.injEq] at h
    exact absurd h.1.symm (oldPoint_ne_newPoint _ _)
  · subst hq
    rw [reflectEnd_point, reflectEnd_old hp, Prod.mk.injEq] at h
    exact absurd h.1 (oldPoint_ne_newPoint _ _)
  · rw [reflectEnd_old hp, reflectEnd_old hq, Prod.mk.injEq] at h
    exact Prod.ext (oldPoint_injective h.1) (sub_right_injective h.2)

/-- Different corners stay different. -/
theorem reflectCorner_injective : Function.Injective (reflectCorner p₀) := fun _ _ h =>
  reflectEnd_injective
    (Prod.ext (congrArg Prod.fst h : _) (sub_left_injective (congrArg Prod.snd h : _)))

/-- A reflected end is none at the new extra point. -/
theorem reflectEnd_fst_ne (t : Fin m × ZMod 4) : (reflectEnd p₀ t).1 ≠ oldPoint p₀ := by
  obtain ⟨p, k⟩ := t
  by_cases hp : p = p₀
  · subst hp
    rw [reflectEnd_point]
    exact (oldPoint_ne_newPoint _ _).symm
  · rw [reflectEnd_old hp]
    exact fun h => hp (oldPoint_injective h)

/-- The arc from a reflected end is the reflected arc. -/
theorem edge_reflectEnd (t : Fin m × ZMod 4) :
    edge p₀ edge₀ (reflectEnd p₀ t) = reflectEnd p₀ (edge₀ t) := by
  obtain ⟨p, k⟩ := t
  by_cases hp : p = p₀
  · subst hp
    rw [reflectEnd_point, edge_side ((pathEdge_side (sideTarget k).1 (sideTarget k).2 k).2 rfl)]
  · rw [reflectEnd_old hp, edge_old hp, sub_sub_cancel]

/-- The corner after a reflected end. -/
theorem faceNext_reflectEnd (t : Fin m × ZMod 4) :
    faceNext (edge p₀ edge₀) (reflectEnd p₀ t) = reflectCorner p₀ (edge₀ t) := by
  rw [faceNext, edge_reflectEnd]
  rfl

/-- **Reflection reverses the circuits.** -/
theorem faceNext_reflectCorner (h : ∀ d, edge₀ (edge₀ d) = d) (c : Fin m × ZMod 4)
    (hc : (faceNext edge₀ c).1 ≠ p₀) :
    faceNext (edge p₀ edge₀) (reflectCorner p₀ (faceNext edge₀ c)) = reflectCorner p₀ c := by
  have hc' : (edge₀ c).1 ≠ p₀ := hc
  have e : reflectCorner p₀ (faceNext edge₀ c) = reflectEnd p₀ (edge₀ c) := by
    show reflectCorner p₀ ((edge₀ c).1, (edge₀ c).2 - 1) = reflectEnd p₀ ((edge₀ c).1, (edge₀ c).2)
    rw [reflectCorner_old hc', reflectEnd_old hc', neg_sub]
  rw [e, faceNext_reflectEnd, h]

/-- The next corner inside the piece. -/
theorem faceNext_inner {s u : Path × ZMod 4} (h : pieceNext s = some u) :
    faceNext (edge p₀ edge₀) (newPoint s.1, s.2) = (newPoint u.1, u.2) := by
  unfold pieceNext at h
  rcases hs : pathEdge s.1 s.2 with t | t
  · rw [hs] at h
    obtain rfl : (t.1, t.2 - 1) = u := Option.some.inj h
    rw [faceNext, edge_inner hs]
  · rw [hs] at h
    simp at h

/-- The corner after a corner at the new extra point. -/
theorem faceNext_extra (j : ZMod 4) :
    faceNext (edge p₀ edge₀) (oldPoint p₀, j) = (newPoint (topCorner j).1, (topCorner j).2) := by
  rw [faceNext, edge_extra]
  rfl

/-- The corner at the new extra point after a cell at the top. -/
theorem faceNext_top {q : Path} {j i : ZMod 4} (h : pathEdge q j = Sum.inr (Sum.inl i)) :
    faceNext (edge p₀ edge₀) (newPoint q, j) = (oldPoint p₀, i - 1) := by
  rw [faceNext, edge_top h]

/-- The ends fall into those at the new extra point, those of arcs inside the piece or to the new
extra point, and reflected ones. -/
theorem end_cases (d : Fin (m + 8) × ZMod 4) :
    (∃ j, d = (oldPoint p₀, j)) ∨
      (∃ q j t, pathEdge q j = Sum.inl t ∧ d = (newPoint q, j)) ∨
      (∃ q j i, pathEdge q j = Sum.inr (Sum.inl i) ∧ d = (newPoint q, j)) ∨
      ∃ t, d = reflectEnd p₀ t := by
  obtain ⟨z, j⟩ := d
  rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · by_cases hp : p = p₀
    · exact Or.inl ⟨j, by rw [hp]⟩
    · exact Or.inr (Or.inr (Or.inr ⟨(p, 1 - j), by rw [reflectEnd_old hp, sub_sub_cancel]⟩))
  · rcases hq : pathEdge q j with t | i | i
    · exact Or.inr (Or.inl ⟨q, j, t, hq, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨q, j, i, hq, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(p₀, i), by
        rw [reflectEnd_point, (pathEdge_side q j i).1 hq]⟩))

/-- An arc has two ends. -/
theorem edge_edge (h : ∀ d, edge₀ (edge₀ d) = d) (d : Fin (m + 8) × ZMod 4) :
    edge p₀ edge₀ (edge p₀ edge₀ d) = d := by
  rcases end_cases (p₀ := p₀) d with ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
  · rw [edge_extra, edge_top ((pathEdge_top (topTarget j).1 (topTarget j).2 j).2 rfl)]
  · rw [edge_inner hq, edge_inner (pathEdge_inner (q, j) t hq).1]
  · rw [edge_top hq, edge_extra, (pathEdge_top q j i).1 hq]
  · rw [edge_reflectEnd, edge_reflectEnd, h]

/-- The two ends differ. -/
theorem edge_ne (h : ∀ d, edge₀ d ≠ d) (d : Fin (m + 8) × ZMod 4) : edge p₀ edge₀ d ≠ d := by
  rcases end_cases (p₀ := p₀) d with ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
  · rw [edge_extra]
    exact fun e => oldPoint_ne_newPoint _ _ (congrArg Prod.fst e).symm
  · rw [edge_inner hq]
    exact fun e => (pathEdge_inner (q, j) t hq).2
      (Prod.ext (newPoint_injective (congrArg Prod.fst e : _)) (congrArg Prod.snd e : _))
  · rw [edge_top hq]
    exact fun e => oldPoint_ne_newPoint _ _ (congrArg Prod.fst e)
  · rw [edge_reflectEnd]
    exact fun e => h t (reflectEnd_injective e)

/-- The marked reflected ends. -/
theorem mem_marked_reflectEnd (h₀ : (p₀, 0) ∈ P₀) (t : Fin m × ZMod 4) :
    reflectEnd p₀ t ∈ marked p₀ P₀ ↔ (t.1, t.2 - 1) ∈ P₀ := by
  obtain ⟨p, k⟩ := t
  by_cases hp : p = p₀
  · subst hp
    rw [reflectEnd_point, mem_marked_new]
    rcases cornerCell_side (sideTarget k).1 (sideTarget k).2 k
        ((pathEdge_side (sideTarget k).1 (sideTarget k).2 k).2 rfl) with
      ⟨rfl, ho⟩ | ⟨-, ho, h3, he⟩
    · simp [IsMarkedCell, ho, h₀]
    · simp [IsMarkedCell, ho, h3, he]
  · rw [reflectEnd_old hp, mem_marked_old hp, neg_sub]

/-- The marked reflected corners. -/
theorem mem_marked_reflectCorner (h₀ : (p₀, 0) ∈ P₀) (c : Fin m × ZMod 4) :
    reflectCorner p₀ c ∈ marked p₀ P₀ ↔ c ∈ P₀ := by
  obtain ⟨p, k⟩ := c
  by_cases hp : p = p₀
  · subst hp
    rw [reflectCorner_point, mem_marked_new]
    by_cases hk : k = 0
    · subst hk
      simp [IsMarkedCell, (cornerCell_sideCorner 0).1.2 rfl, h₀]
    · obtain ⟨ho, hs⟩ := cornerCell_sideCorner k
      obtain ⟨h3, he⟩ := hs hk
      simp [IsMarkedCell, mt ho.1 hk, h3, he]
  · rw [reflectCorner_old hp, mem_marked_old hp, neg_neg]

/-- **The marked corners fill whole faces.** -/
theorem faceNext_mem_marked (h₀ : (p₀, 0) ∈ P₀) (he : ∀ d, edge₀ (edge₀ d) = d)
    (hP : ∀ d, faceNext edge₀ d ∈ P₀ ↔ d ∈ P₀) (d : Fin (m + 8) × ZMod 4) :
    faceNext (edge p₀ edge₀) d ∈ marked p₀ P₀ ↔ d ∈ marked p₀ P₀ := by
  rcases end_cases (p₀ := p₀) d with ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
  · rw [faceNext_extra, mem_marked_new, mem_marked_extra, IsMarkedCell,
      (cornerCell_topCorner j).1]
    exact or_iff_left_of_imp fun h => by_contra fun hj => (cornerCell_topCorner j).2 hj h.1
  · rw [faceNext, edge_inner hq, mem_marked_new, mem_marked_new]
    rcases cornerCell_next q j t hq with e | ⟨e, e'⟩
    · rw [e]
    · simp [IsMarkedCell, e, e']
  · obtain ⟨ho, hs⟩ := cornerCell_top_outer q j i hq
    rw [faceNext_top hq, mem_marked_extra, mem_marked_new, IsMarkedCell, ho, sub_eq_zero]
    exact (or_iff_left_of_imp fun h => by_contra fun hi => hs hi h.1).symm
  · rw [faceNext_reflectEnd, mem_marked_reflectCorner h₀, mem_marked_reflectEnd h₀, ← hP (edge₀ t),
      faceNext, he]

end FloerTheory.DiagonalPiece
