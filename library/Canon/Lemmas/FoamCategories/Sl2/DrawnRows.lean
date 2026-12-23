/-
Every link diagram cut into rows is drawn by a closed composite of rungs and crossings.
-/
import Canon.Lemmas.FoamCategories.Sl2.DiagramCircles
import Canon.Lemmas.FoamCategories.Sl2.DrawnDiagrams
import Canon.Lemmas.FoamCategories.Sl2.SlicedStrands

/-!
# Row diagrams of closed composites

A link diagram in general position with respect to the height is cut into rows, each with one
crossing, maximum or minimum beside vertical strands.  Every such picture is drawn by a closed
composite of rungs and crossings, apart from rows that consist of vertical strands.

## Main results

* `FoamCat.LadderMoves.exists_rows`: the moves on labels draw every such picture.
* `FoamCat.Sl2.exists_properRows_linkRows`: so closed composites draw every such picture.
* `FoamCat.Sl2.properRows_linkRows`: and nothing else.
* `FoamCat.Sl2.toPD_properRows_linkRows`: the code of the picture is that of the composite.
-/

open Diagram PresentedBicategory

namespace FoamCat

variable {P : ℕ → List (List Elementary) → List (Fin 3) → Prop} {B : ℕ}

/-- The rows with a piece that is not a vertical strand. -/
abbrev properRows (w : List (List Elementary)) : List (List Elementary) :=
  w.filter fun s => s.any (· ≠ .id)

/-- The word is drawn up to the labels, apart from rows of vertical strands. -/
def DrawsProper (P : ℕ → List (List Elementary) → List (Fin 3) → Prop) (B : ℕ)
    (w : List (List Elementary)) (l : List (Fin 3)) : Prop :=
  ∃ w', P B w' l ∧ properRows w' = w

theorem LadderMoves.drawsProper_perm (hP : LadderMoves P) {w : List (List Elementary)}
    {l l' : List (Fin 3)} (hl : l.Perm l') : DrawsProper P B w l → DrawsProper P B w l' := by
  suffices H : ∀ u, DrawsProper P B w (u ++ l) → DrawsProper P B w (u ++ l') from fun h => H [] h
  induction hl with
  | nil => exact fun _ h => h
  | cons x _ ih => exact fun u h => by simpa using ih (u ++ [x]) (by simpa using h)
  | swap x y l =>
    intro u h
    by_cases hxy : y = x
    · exact hxy ▸ h
    · obtain ⟨w', hw, e⟩ := h
      exact ⟨_, hP.swap _ _ u l y x hxy hw, by simp [← e, properRows]⟩
  | trans _ _ ih₁ ih₂ => exact fun u h => ih₂ u (ih₁ u h)

/-- A row with one piece that is not a vertical strand. -/
theorem exists_eq_sliceRow {s : List Elementary} (h : s.countP (fun e => e ≠ .id) = 1) :
    ∃ (i j : ℕ) (e : Elementary), e ≠ .id ∧ s = sliceRow i e j := by
  induction s with
  | nil => simp at h
  | cons x s ih =>
    by_cases hx : x = .id
    · subst hx
      obtain ⟨i, j, e, he, rfl⟩ := ih (by simpa using h)
      exact ⟨i + 1, j, e, he, by simp [sliceRow, List.replicate_succ]⟩
    · rw [List.countP_cons_of_pos (by simpa using hx), Nat.add_eq_right, List.countP_eq_zero] at h
      exact ⟨0, s.length, x, hx, congrArg (x :: ·)
        (List.eq_replicate_iff.2 ⟨rfl, fun e he => by simpa using h e he⟩)⟩

/-- The ends of a row with one piece. -/
theorem simpleEnds_sliceRow (i j : ℕ) (e : Elementary) (b : Bool) :
    simpleEnds (sliceRow i e j) b = i + e.ends b + j := by
  simp [simpleEnds, sliceRow, show Elementary.id.ends b = 1 from rfl, add_assoc]

/-- A row with a proper piece stays. -/
theorem properRows_cons {w : List (List Elementary)} {i j : ℕ} {e : Elementary} (he : e ≠ .id) :
    properRows (sliceRow i e j :: w) = sliceRow i e j :: properRows w := by
  simp [properRows, sliceRow, he]

/-- One more crossing is drawn. -/
theorem LadderMoves.exists_crossing (hP : LadderMoves P) {w : List (List Elementary)}
    {i j t B₀ : ℕ} (b : Bool) (ht : i + 2 + j = t)
    (ih : ∀ B a (l : List (Fin 3)), B₀ ≤ a → i + 2 + j + 2 * a = 2 * B → l.count 0 = a →
      l.count 2 = a → l.count 1 = i + 2 + j → DrawsProper P B w l) :
    ∃ B₀, ∀ B a (l : List (Fin 3)), B₀ ≤ a → t + 2 * a = 2 * B → l.count 0 = a → l.count 2 = a →
      l.count 1 = t → DrawsProper P B (sliceRow i (crossPiece b) j :: w) l := by
  refine ⟨B₀, fun B a l ha hB h0 h2 h1 => ?_⟩
  obtain ⟨w', hw', e⟩ := ih B a (List.replicate i 1 ++ 1 :: 1 ::
    (List.replicate j 1 ++ List.replicate a 2 ++ List.replicate a 0)) ha (by omega)
    (by simp [List.count_replicate]) (by simp [List.count_replicate])
    (by simp [List.count_replicate]; omega)
  refine hP.drawsProper_perm ?_ ⟨_, hP.crossing B w' _ _ b hw', ?_⟩
  · refine perm_of_count ?_ ?_ ?_ <;> simp [List.count_replicate] <;> omega
  · rw [properRows_cons (by cases b <;> simp [crossPiece]), e]
    simp [List.count_replicate]

/-- **The moves on labels draw every sliced word**, on enough uprights and up to every place of the
labels, apart from rows of vertical strands. -/
theorem LadderMoves.exists_rows (hP : LadderMoves P) {w : List (List Elementary)} {t : ℕ}
    (h : IsSliced w 0 t) (hw : ∀ s ∈ w, s.countP (fun e => e ≠ .id) = 1) :
    ∃ B₀, ∀ B a (l : List (Fin 3)), B₀ ≤ a → t + 2 * a = 2 * B → l.count 0 = a → l.count 2 = a →
      l.count 1 = t → DrawsProper P B w l := by
  induction w generalizing t with
  | nil =>
    obtain rfl : 0 = t := h
    refine ⟨0, fun B a l _ hB h0 h2 h1 => hP.drawsProper_perm (perm_of_count ?_ ?_ ?_)
      ⟨[], hP.start B, rfl⟩⟩ <;> simp [List.count_replicate] <;> omega
  | cons s w ih =>
    obtain ⟨B₀, ih⟩ := ih h.2 fun s hs => hw s (List.mem_cons_of_mem _ hs)
    obtain ⟨i, j, e, he, rfl⟩ := exists_eq_sliceRow (hw s List.mem_cons_self)
    have ht := h.1
    rw [simpleEnds_sliceRow] at ht ih
    cases e with
    | id => exact absurd rfl he
    | min =>
      change i + 2 + j = t at ht
      change ∀ B a (l : List (Fin 3)), B₀ ≤ a → i + 0 + j + 2 * a = 2 * B → l.count 0 = a →
        l.count 2 = a → l.count 1 = i + 0 + j → DrawsProper P B w l at ih
      refine ⟨B₀, fun B a l ha hB h0 h2 h1 => ?_⟩
      obtain ⟨w', hw', e⟩ := ih B (a + 1) (List.replicate i 1 ++ 2 :: 0 ::
        (List.replicate j 1 ++ List.replicate a 2 ++ List.replicate a 0)) (by omega) (by omega)
        (by simp [List.count_replicate]) (by simp [List.count_replicate])
        (by simp [List.count_replicate])
      refine hP.drawsProper_perm ?_ ⟨_, hP.birth B w' _ _ hw', ?_⟩
      · refine perm_of_count ?_ ?_ ?_ <;> simp [List.count_replicate] <;> omega
      · rw [properRows_cons he, e]
        simp [List.count_replicate]
    | max =>
      change i + 0 + j = t at ht
      change ∀ B a (l : List (Fin 3)), B₀ ≤ a → i + 2 + j + 2 * a = 2 * B → l.count 0 = a →
        l.count 2 = a → l.count 1 = i + 2 + j → DrawsProper P B w l at ih
      refine ⟨B₀ + 1, fun B a l ha hB h0 h2 h1 => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨w', hw', e⟩ := ih B a (List.replicate i 1 ++ 1 :: 1 ::
        (List.replicate j 1 ++ List.replicate a 2 ++ List.replicate a 0)) (by omega) (by omega)
        (by simp [List.count_replicate]) (by simp [List.count_replicate])
        (by simp [List.count_replicate]; omega)
      refine hP.drawsProper_perm ?_ ⟨_, hP.death B w' _ _ hw', ?_⟩
      · refine perm_of_count ?_ ?_ ?_ <;> simp [List.count_replicate] <;> omega
      · rw [properRows_cons he, e]
        simp [List.count_replicate]
    | crossPos => exact hP.exists_crossing true ht ih
    | crossNeg => exact hP.exists_crossing false ht ih

namespace Sl2

/-- **Every link diagram cut into rows** with one piece each beside vertical strands is drawn by a
closed composite, apart from rows of vertical strands. -/
theorem exists_properRows_linkRows {D : List (List Elementary)} (hD : IsSliced D 0 0)
    (hrow : ∀ r ∈ D, r.countP (fun e => e ≠ .id) = 1) :
    ∃ (m : ℕ) (ℓ : Labels m) (w : List (Letter m)), 2 ≤ m ∧ IsClosedLabels ℓ ∧
      wordAct Letter.act w (some ℓ) = some ℓ ∧ properRows (linkRows (some ℓ) w) = D := by
  obtain ⟨B₀, h⟩ := ladderMoves_draws.exists_rows hD hrow
  obtain ⟨rows, ⟨W, ℓ, hW, hl, rfl⟩, hr⟩ := h (B₀ + 1) (B₀ + 1)
    (List.replicate (B₀ + 1) 2 ++ List.replicate (B₀ + 1) 0) (Nat.le_succ _) (by omega)
    (by simp [List.count_replicate]) (by simp [List.count_replicate])
    (by simp [List.count_replicate])
  obtain rfl : ℓ = fun j : Fin (2 * (B₀ + 1)) => if (j : ℕ) < B₀ + 1 then (2 : Fin 3) else 0 := by
    funext j
    have h' : some (ℓ j) =
        (List.replicate (B₀ + 1) (2 : Fin 3) ++ List.replicate (B₀ + 1) 0)[(j : ℕ)]? := by
      rw [← hl, List.getElem?_ofFn, dif_pos j.isLt]
    simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate] at h'
    split_ifs at h' ⊢ <;> simp_all
  exact ⟨_, _, W, by omega, fun j => by split_ifs <;> decide, hW, hr⟩

variable {m : ℕ}

/-- A factor draws at most one piece that is not a vertical strand. -/
theorem Letter.countP_row_le (L : Letter m) (ℓ ℓ' : Labels m) :
    (L.row ℓ ℓ').countP (fun e => e ≠ .id) ≤ 1 := by
  have h : (L.piece ℓ ℓ').length ≤ 1 := by
    unfold Letter.piece
    split
    · split_ifs <;> rfl
    all_goals simp
  have h0 : ∀ n, (List.replicate n Elementary.id).countP (fun e => e ≠ .id) = 0 := fun n => by
    simp [List.countP_replicate]
  rw [Letter.row, List.countP_append, List.countP_append, h0, h0, zero_add, add_zero]
  exact List.countP_le_length.trans h

/-- The rows of a composite have at most one piece that is not a vertical strand. -/
theorem countP_linkRows_le (x : Option (Labels m)) : ∀ (w : List (Letter m)), ∀ r ∈ linkRows x w,
    r.countP (fun e => e ≠ .id) ≤ 1
  | [], r, h => by simp [linkRows] at h
  | L :: w, r, h => by
    rw [linkRows] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact L.countP_row_le _ _
      · exact countP_linkRows_le x w r h
    · exact countP_linkRows_le x w r h

variable {ℓ : Labels m} {w : List (Letter m)}

/-- What a closed composite draws is a link diagram cut into rows with one piece each beside
vertical strands, apart from rows of vertical strands. -/
theorem properRows_linkRows (hℓ : IsClosedLabels ℓ) (hw : wordAct Letter.act w (some ℓ) = some ℓ) :
    IsSliced (properRows (linkRows (some ℓ) w)) 0 0 ∧
      ∀ r ∈ properRows (linkRows (some ℓ) w), r.countP (fun e => e ≠ .id) = 1 := by
  refine ⟨isSliced_filter (isSliced_linkRows_zero hℓ hw), fun r hr => ?_⟩
  obtain ⟨hr, hany⟩ := List.mem_filter.1 hr
  refine le_antisymm (countP_linkRows_le _ w r hr) (List.countP_pos_iff.2 ?_)
  simpa using hany

/-- Rows of vertical strands do not change the code. -/
theorem toPD_properRows_linkRows (hℓ : IsClosedLabels ℓ)
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) :
    Sliced.toPD (properRows (linkRows (some ℓ) w)) = linkDiagram ℓ w :=
  toPD_filter (isSliced_linkRows_zero hℓ hw)

end Sl2

end FoamCat
