/-
The pieces of a tetrahedron that belong to the flags of its dual cellulation.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualSpace.Chain
import Canon.Lemmas.LatticeConjectures.CraneYetter.FlagTables

/-!
# The pieces of the flags of a tetrahedron

The simplices dual to the vertex, edge, two-cell and three-cell of a flag give the corners of a
piece of the tetrahedron, and every piece is that of a flag. So the pieces of the flags cover
the tetrahedron, and a point determines the coordinates in its piece and the corners that count.

## Main definitions

* `LatticeConjectures.DualCellulation.flagPoint`: the point with given coordinates in the piece
  of a flag.

## Main results

* `LatticeConjectures.DualCellulation.flagPoint_mem`, `exists_flagPoint_eq`: the pieces of the
  flags lie in the tetrahedron and cover it.
* `LatticeConjectures.DualCellulation.eq_of_flagPoint_eq`: the point determines the coordinates
  and the corners that count.
-/

open Finset

noncomputable section

namespace LatticeConjectures.DualCellulation

/-- The corners of a flag satisfy the conditions on a piece. -/
theorem flag_corners : ∀ pos s (f : LocalFlag),
    (flagSupport pos s f = univ ∧ ∀ b, ∃ i ∈ flagPair pos s f, isOut pos i = b) ∨
      ∃ j, isOut pos j = s ∧ flagSupport pos s f = univ.erase j := by
  decide

/-- **The corners of a flag are those of a piece.** -/
theorem isPiece_flag (pos s : Bool) (f : LocalFlag) :
    IsPiece pos s (flagSupport pos s f) (flagPair pos s f) (flagCorner pos s f) :=
  ⟨(flagPair_subset pos s f).2.1, (flagPair_subset pos s f).2.2, (flagPair_subset pos s f).1,
    flag_corners pos s f⟩

/-- Each possible choice of corners is that of a flag. -/
theorem exists_flag_corners : ∀ pos s (w m : Fin 4) (o : Option (Fin 4)), w ≠ m → o ≠ some w →
    o ≠ some m → (o = none → isOut pos w ≠ isOut pos m) → (∀ j, o = some j → isOut pos j = s) →
    ∃ f : LocalFlag, flagSupport pos s f = o.elim univ univ.erase ∧
      flagPair pos s f = {w, m} ∧ flagCorner pos s f = w := by
  decide +kernel

/-- **Every piece is that of a flag.** -/
theorem exists_flag_isPiece {pos s : Bool} {E M : Finset (Fin 4)} {w : Fin 4}
    (h : IsPiece pos s E M w) : ∃ f : LocalFlag,
      flagSupport pos s f = E ∧ flagPair pos s f = M ∧ flagCorner pos s f = w := by
  obtain ⟨m, hm, hne⟩ := exists_mem_ne (show 1 < M.card by rw [h.card_edge]; norm_num) w
  have hM : M = {w, m} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, h.mem_edge, hm])
    (by rw [h.card_edge, card_pair hne.symm])).symm
  rcases h.face with ⟨hE, hb⟩ | ⟨j, hj, hE⟩
  · obtain ⟨f, h₁, h₂, h₃⟩ := exists_flag_corners pos s w m none hne.symm nofun nofun
      (fun _ e => by
        obtain ⟨i, hi, hi'⟩ := hb (!isOut pos w)
        rw [hM, mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [e] at hi') nofun
    exact ⟨f, h₁.trans hE.symm, h₂.trans hM.symm, h₃⟩
  · have hout : ∀ i ∈ M, i ≠ j := fun i hi e => by
      simpa [hE, e] using h.edge_subset hi
    obtain ⟨f, h₁, h₂, h₃⟩ := exists_flag_corners pos s w m (some j) hne.symm
      (fun e => hout w h.mem_edge (Option.some.inj e).symm)
      (fun e => hout m hm (Option.some.inj e).symm) nofun
      (fun i e => Option.some.inj e ▸ hj)
    exact ⟨f, h₁.trans hE.symm, h₂.trans hM.symm, h₃⟩

/-- The point with coordinates `t` in the piece of a flag. -/
def flagPoint (pos : Bool) (p : Bool × LocalFlag) (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  piecePoint pos p.1 (flagSupport pos p.1 p.2) (flagPair pos p.1 p.2) (flagCorner pos p.1 p.2) t

/-- The piece of a flag lies in the tetrahedron. -/
theorem flagPoint_mem (pos : Bool) (p : Bool × LocalFlag) {t : Fin 4 → ℝ}
    (ht : t ∈ stdSimplex ℝ (Fin 4)) : flagPoint pos p t ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (ht.1 0) ?_)
    ((isPiece_flag pos p.1 p.2).isChain.chain_le ht.1 i).1,
    ((isPiece_flag pos p.1 p.2).sum_piecePoint t).trans ht.2⟩
  rw [axisPoint]
  split_ifs <;> norm_num

/-- A point with positive weight at the vertex of the cellulation has every coordinate of its
tetrahedron positive. -/
theorem flagPoint_pos {pos : Bool} {p : Bool × LocalFlag} {t : Fin 4 → ℝ}
    (ht : t ∈ stdSimplex ℝ (Fin 4)) (h0 : 0 < t 0) (a : Fin 4) : 0 < flagPoint pos p t a := by
  have h1 := ht.1 1
  have h2 := ht.1 2
  have h3 := ht.1 3
  refine add_pos_of_pos_of_nonneg (mul_pos h0 ?_) ?_
  · unfold axisPoint
    split_ifs <;> norm_num
  · unfold chainPoint
    split_ifs <;> positivity

/-- **The pieces of the flags cover the tetrahedron.** -/
theorem exists_flagPoint_eq (pos : Bool) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    ∃ p, ∃ t ∈ stdSimplex ℝ (Fin 4), flagPoint pos p t = x := by
  obtain ⟨s, E, M, w, t, h, ht, rfl⟩ := exists_piecePoint_eq pos hx.1
  obtain ⟨f, rfl, rfl, rfl⟩ := exists_flag_isPiece h
  exact ⟨(s, f), t, ⟨ht, (h.sum_piecePoint t).symm.trans hx.2⟩, rfl⟩

/-- **A point determines the coordinates in a piece of a flag and the corners that count.** -/
theorem eq_of_flagPoint_eq (pos : Bool) {p q : Bool × LocalFlag} {t u : Fin 4 → ℝ}
    (ht : t ∈ stdSimplex ℝ (Fin 4)) (hu : u ∈ stdSimplex ℝ (Fin 4))
    (h : flagPoint pos p t = flagPoint pos q u) :
    t = u ∧ LocalAgree pos {i | 0 < t i} p q := by
  obtain ⟨e, h0, h1, h2, h3⟩ :=
    (isPiece_flag pos p.1 p.2).eq_of_piecePoint_eq (isPiece_flag pos q.1 q.2) ht.1 hu.1 h
  exact ⟨e, fun hi => h0 hi.ne', fun hi => h1 hi.ne', fun hi => h2 hi.ne', fun hi => h3 hi.ne'⟩

end LatticeConjectures.DualCellulation

end
