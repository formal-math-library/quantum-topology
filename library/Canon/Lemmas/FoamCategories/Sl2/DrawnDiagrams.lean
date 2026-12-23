/-
Every link diagram is drawn by a closed composite of rungs and crossings.
-/
import Canon.FoamCategories.Sl2.LinkDiagram
import Canon.Lemmas.FoamCategories.Sl2.RungLists
import Canon.Lemmas.FoamCategories.Sl2.SlicedDiagram

/-!
# Link diagrams of closed composites

The moves on lists of labels that draw every link diagram are made by rungs and crossings, so
every link diagram is that of a closed composite.

## Main results

* `FoamCat.Sl2.exists_linkDiagram_iso`: the theorem.
-/

open Diagram PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A composite from `ℓ₀` draws the word up to the listed labels. -/
def Draws (ℓ₀ : Labels m) (w : List (List Elementary)) (l : List (Fin 3)) : Prop :=
  ∃ (W : List (Letter m)) (ℓ : Labels m),
    wordAct Letter.act W (some ℓ₀) = some ℓ ∧ List.ofFn ℓ = l ∧ linkRows (some ℓ₀) W = w

/-- One more factor draws one more row. -/
theorem Draws.cons {ℓ₀ : Labels m} {w : List (List Elementary)} {l l' : List (Fin 3)}
    {r : List Elementary} (h : Draws ℓ₀ w l)
    (hL : ∀ ℓ : Labels m, List.ofFn ℓ = l → ∃ (L : Letter m) (ℓ' : Labels m),
      L.act (some ℓ) = some ℓ' ∧ List.ofFn ℓ' = l' ∧ L.row ℓ ℓ' = r) :
    Draws ℓ₀ (r :: w) l' := by
  obtain ⟨W, ℓ, hW, hl, hr⟩ := h
  obtain ⟨L, ℓ', hact, hl', hrow⟩ := hL ℓ hl
  have h' : wordAct Letter.act (L :: W) (some ℓ₀) = some ℓ' := by rw [wordAct_cons, hW, hact]
  exact ⟨L :: W, ℓ', h', hl', by simp [linkRows, hW, hact, hr, hrow]⟩

/-- The labels at a node of listed labels. -/
theorem labels_at_node {a : Step m} {ℓ : Labels m} {u v : List (Fin 3)} {p q : Fin 3}
    (hi : (a.2 : ℕ) = u.length) (hℓ : List.ofFn ℓ = u ++ p :: q :: v) :
    ℓ a.left = p ∧ ℓ a.right = q := by
  have h : ∀ (k : ℕ) (hk : k < m), some (ℓ ⟨k, hk⟩) = (u ++ p :: q :: v)[k]? := fun k hk => by
    rw [← hℓ, List.getElem?_ofFn, dif_pos hk]
  refine ⟨Option.some.inj ((h _ a.left.isLt).trans ?_), Option.some.inj ((h _ a.right.isLt).trans ?_)⟩
  · show (u ++ p :: q :: v)[(a.2 : ℕ)]? = some p
    simp [hi]
  · show (u ++ p :: q :: v)[(a.2 : ℕ) + 1]? = some q
    simp [hi]

/-- The row of a factor at a node of listed labels. -/
theorem Letter.row_eq {L : Letter m} {ℓ ℓ' : Labels m} {u v : List (Fin 3)} {p q : Fin 3}
    (hi : (L.step.2 : ℕ) = u.length) (hℓ : List.ofFn ℓ = u ++ p :: q :: v) :
    L.row ℓ ℓ' = List.replicate (u.count 1) .id ++ L.piece ℓ ℓ' ++
      List.replicate (v.count 1) .id := by
  have h1 : ((L.step.left : ℕ)) = u.length := hi
  have h2 : ((L.step.right : ℕ)) = u.length + 1 := congrArg (· + 1) hi
  simp [Letter.row, hℓ, h1, h2, List.drop_append,
    List.drop_eq_nil_of_le (show u.length ≤ u.length + 1 + 1 by omega),
    show u.length + 1 + 1 - u.length = 2 by omega]

/-- The moves that draw link diagrams are made by rungs and crossings. -/
theorem ladderMoves_draws :
    LadderMoves fun B w l =>
      Draws (fun j : Fin (2 * B) => if (j : ℕ) < B then (2 : Fin 3) else 0) w l where
  start B := by
    refine ⟨[], _, rfl, List.ext_getElem (by simp; omega) fun k h1 h2 => ?_, rfl⟩
    simp only [List.getElem_ofFn, List.getElem_append, List.length_replicate,
      List.getElem_replicate]
    split_ifs <;> rfl
  swap B w u v p q hpq h := by
    refine h.cons fun ℓ hℓ => ?_
    obtain ⟨l, ℓ', hact, hi, hℓ'⟩ := exists_rung (a' := q) (b' := p) hℓ (by omega) hpq
    refine ⟨.rung l, ℓ', hact, hℓ', ?_⟩
    obtain ⟨e1, e2⟩ := labels_at_node hi hℓ
    obtain ⟨e3, e4⟩ := labels_at_node hi hℓ'
    rw [Letter.row_eq (L := .rung l) hi hℓ]
    have hc : ([p, q].count 1 = 0 ∧ [q, p].count 1 = 0) ∨
        ([p, q].count 1 = 1 ∧ [q, p].count 1 = 1) := by
      fin_cases p <;> fin_cases q <;> simp_all
    have hn : (u ++ p :: q :: v).count 1 = u.count 1 + [p, q].count 1 + v.count 1 := by
      simp [List.count_append, List.count_cons]
      omega
    rw [hn]
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      simp [Letter.piece, Letter.step, e1, e2, e3, e4, c1, c2, List.replicate_append_replicate,
        ← List.replicate_succ, add_assoc, add_comm 1]
  birth B w u v h := by
    refine h.cons fun ℓ hℓ => ?_
    obtain ⟨l, ℓ', hact, hi, hℓ'⟩ :=
      exists_rung (a' := 1) (b' := 1) hℓ (by simp) (by decide)
    refine ⟨.rung l, ℓ', hact, hℓ', ?_⟩
    obtain ⟨e1, e2⟩ := labels_at_node hi hℓ
    obtain ⟨e3, e4⟩ := labels_at_node hi hℓ'
    rw [Letter.row_eq (L := .rung l) hi hℓ]
    simp [Letter.piece, Letter.step, e1, e2, e3, e4, sliceRow]
  death B w u v h := by
    refine h.cons fun ℓ hℓ => ?_
    obtain ⟨l, ℓ', hact, hi, hℓ'⟩ :=
      exists_rung (a' := 2) (b' := 0) hℓ (by simp) (by decide)
    refine ⟨.rung l, ℓ', hact, hℓ', ?_⟩
    obtain ⟨e1, e2⟩ := labels_at_node hi hℓ
    obtain ⟨e3, e4⟩ := labels_at_node hi hℓ'
    rw [Letter.row_eq (L := .rung l) hi hℓ]
    simp [Letter.piece, Letter.step, e1, e2, e3, e4, sliceRow]
  crossing B w u v b h := by
    refine h.cons fun ℓ hℓ => ?_
    have hlen := congrArg List.length hℓ
    simp only [List.length_ofFn, List.length_append, List.length_cons] at hlen
    obtain ⟨a, ha, ha'⟩ : ∃ a : Step (2 * B), (a.2 : ℕ) = u.length ∧ a.1 = if b then 1 else -1 :=
      ⟨(_, ⟨u.length, by omega⟩), rfl, rfl⟩
    obtain ⟨e1, e2⟩ := labels_at_node ha hℓ
    have hsw : ℓ ∘ Equiv.swap a.left a.right = ℓ := funext fun k => by
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, e1, e2]
      · rw [h2, e1, e2]
      · rfl
    refine ⟨.crossing a, ℓ, by simp [Letter.act, hsw], hℓ, ?_⟩
    rw [Letter.row_eq (L := .crossing a) ha hℓ]
    cases b <;> simp [Letter.piece, Letter.step, e1, e2, sliceRow, crossPiece, ha',
      show (-1 : ℤˣ) ≠ 1 by decide]

/-- **Every link diagram is that of a closed composite.** -/
theorem exists_linkDiagram_iso (D : PD) :
    ∃ (m : ℕ) (ℓ : Labels m) (w : List (Letter m)), 2 ≤ m ∧ IsClosedLabels ℓ ∧
      wordAct Letter.act w (some ℓ) = some ℓ ∧ (linkDiagram ℓ w).Iso D := by
  obtain ⟨B₀, h⟩ := exists_ladder_diagram D ladderMoves_draws
  obtain ⟨rows, -, ⟨W, ℓ, hW, hl, rfl⟩, hiso⟩ := h (B₀ + 1) (Nat.le_succ _)
  obtain rfl : ℓ = fun j : Fin (2 * (B₀ + 1)) => if (j : ℕ) < B₀ + 1 then (2 : Fin 3) else 0 := by
    funext j
    have h' : some (ℓ j) =
        (List.replicate (B₀ + 1) (2 : Fin 3) ++ List.replicate (B₀ + 1) 0)[(j : ℕ)]? := by
      rw [← hl, List.getElem?_ofFn, dif_pos j.isLt]
    simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate] at h'
    split_ifs at h' ⊢ <;> simp_all
  exact ⟨_, _, W, by omega, fun j => by split_ifs <;> decide, hW, hiso⟩

end FoamCat.Sl2
