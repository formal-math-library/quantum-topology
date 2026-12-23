/-
The surfaces of the membrane between two resolutions of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity

/-!
# Surfaces of a step of a drawn braid closure

In the middle plane of the membrane between two resolutions that differ at a letter, the two ways
through the square add at most three segments and two points to the circles of the smooth
resolution.  So all surfaces have Euler characteristic zero, but for that of the two colours at
the letter, which has minus one.

* `GlFoam.BraidDrawing.pairEuler_square`: the middle plane.
* `GlFoam.BraidDrawing.eulerChar_monochrome_step`, `GlFoam.BraidDrawing.eulerChar_bichrome_step`:
  the Euler characteristics.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

namespace BraidDrawing

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ}

open Classical in
/-- The pieces selected by the colours of a smooth and of a thick resolution and by the membrane
have, with the membrane, Euler characteristic minus one if both colours at the letter are
selected, and zero otherwise. -/
theorem pairEuler_square {u v : (diagram w).State} {c : Fin w.length}
    (hoff : ∀ d, d ≠ c → wide w v d = wide w u d) (hu : wide w u c = false)
    (hv : wide w v c = true) (a : LevelColouring w N u) (hkeep : a.1 c.succ = a.1 c.castSucc)
    {S : Finset (Fin N) → Prop} (h₀ : ¬ S ∅)
    (h₂ : S {a.1 c.castSucc (hi w c), a.1 c.castSucc (lo w c)} ↔
      ¬ (S {a.1 c.castSucc (lo w c)} ↔ S {a.1 c.castSucc (hi w c)}))
    (hzero : ((diagram w).resolution u).eulerOf
      (Finset.univ.filter fun e => S ((levelColouringEquiv w N u a).1 e)) = 0) :
    (if S {a.1 c.castSucc (lo w c)} then 1 else 0) +
        pairEuler ((Finset.univ.filter fun x => S (pieceColour w N u a.1 x) ∨
          S (pieceColour w N v a.1 x) ∨
          S {a.1 c.castSucc (lo w c)} ∧ (diagram w).IsSquarePiece c x).image
            (diagram w).pieceEnds) =
      if S {a.1 c.castSucc (lo w c)} ∧ S {a.1 c.castSucc (hi w c)} then -1 else 0 := by
  set x₀ := a.1 c.castSucc (lo w c) with hx₀
  set y₀ := a.1 c.castSucc (hi w c) with hy₀
  set U := Finset.univ.filter fun x => S (pieceColour w N u a.1 x) with hU
  set E : Finset (diagram w).Piece :=
    (if S {x₀} then {.inr (c, 4), .inr (c, 5)} else ∅) ∪
      if S {x₀} ∧ ¬ S {y₀} then {.inr (c, 2)} else ∅ with hE
  have gsq : ∀ k : Fin 8, pieceColour w N u a.1 (.inr (c, k)) =
      ![{y₀}, {x₀}, {y₀}, {x₀}, ∅, ∅, {x₀}, {y₀}] k := fun k => by
    simp only [pieceColour, Sum.elim_inr, ladderColour, hu, hkeep, ← hx₀, ← hy₀,
      Bool.false_eq_true, if_false]
  have gsq' : ∀ k : Fin 8, pieceColour w N v a.1 (.inr (c, k)) =
      ![{y₀}, {x₀}, {y₀, x₀}, ∅, {x₀}, {x₀}, {x₀}, {y₀}] k := fun k => by
    simp only [pieceColour, Sum.elim_inr, ladderColour, hv, hkeep, ← hx₀, ← hy₀, if_true]
  have hmemU : ∀ k : Fin 8, Sum.inr (c, k) ∈ U ↔
      S (![{y₀}, {x₀}, {y₀}, {x₀}, ∅, ∅, {x₀}, {y₀}] k) := fun k =>
    Finset.mem_filter.trans
      ((and_iff_right (Finset.mem_univ _)).trans (iff_of_eq (congrArg S (gsq k))))
  have hsel : (Finset.univ.filter fun x => S (pieceColour w N u a.1 x) ∨
      S (pieceColour w N v a.1 x) ∨ S {x₀} ∧ (diagram w).IsSquarePiece c x) = U ∪ E := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hU, hE]
    by_cases hx : (diagram w).IsSquarePiece c x
    · obtain ⟨k, hk, rfl⟩ := hx
      have hsq : (diagram w).IsSquarePiece c (.inr (c, k)) := ⟨k, hk, rfl⟩
      erw [gsq, gsq']
      rcases hk with rfl | rfl | rfl | rfl <;> by_cases h₁ : S {x₀} <;>
        by_cases h₃ : S {y₀} <;> simp_all
    · rw [pieceColour_eq_of_not_square hoff a.1 hx]
      have hno : x ∉ ({.inr (c, 4), .inr (c, 5)} : Finset (diagram w).Piece) ∧
          x ∉ ({.inr (c, 2)} : Finset (diagram w).Piece) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨⟨fun e => hx ⟨4, by simp, e⟩, fun e => hx ⟨5, by simp, e⟩⟩,
          fun e => hx ⟨2, by simp, e⟩⟩
      split_ifs <;> simp [hx, hno]
  have hvalid : ∀ x ∈ U ∪ E, (diagram w).IsValidPiece x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · refine (diagram w).isValidPiece_of_present (r := u) fun h => h₀ ?_
      have hxS := (Finset.mem_filter.1 hx).2
      rwa [Finset.card_eq_zero.1 (((isPieceColouring_pieceColour a.2).card x).trans h)] at hxS
    · rintro e rfl
      simp only [hE, Finset.mem_union] at hx
      rcases hx with hx | hx <;> split_ifs at hx <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx
      · rcases hx with hx | hx <;> exact absurd hx Sum.inl_ne_inr
      · exact absurd hx Sum.inl_ne_inr
  have hdisj : Disjoint U E := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    simp only [hE, Finset.mem_union] at hx'
    rcases hx' with h | h <;> split_ifs at h with hh <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at h
    · rcases h with rfl | rfl
      exacts [h₀ (by simpa using (hmemU 4).1 hx), h₀ (by simpa using (hmemU 5).1 hx)]
    · subst h
      exact hh.2 (by simpa using (hmemU 2).1 hx)
  have hbase : pairEuler (U.image (diagram w).pieceEnds) = 0 := by
    rw [← hzero, PlaneWeb.eulerOf_eq_pairEuler, (diagram w).image_ends_select _ h₀,
      pieceColour_levelColouringEquiv]
  -- the points that the selection adds
  have hends : pairEnds ((U ∪ E).image (diagram w).pieceEnds) =
      pairEnds (U.image (diagram w).pieceEnds) ∪
      if S {x₀} ∧ ¬ S {y₀} then {(diagram w).node c 4, (diagram w).node c 7} else ∅ := by
    rw [Finset.image_union, pairEnds_union]
    have mem : ∀ k : Fin 8, Sum.inr (c, k) ∈ U →
        ∀ p, p ∈ (diagram w).pieceEnds (.inr (c, k)) →
        p ∈ pairEnds (U.image (diagram w).pieceEnds) := fun k hk p hp =>
      mem_pairEnds.2 ⟨_, Finset.mem_image_of_mem _ hk, hp⟩
    have ends45 : ∀ p, p ∈ pairEnds
        (({.inr (c, 4), .inr (c, 5)} : Finset (diagram w).Piece).image (diagram w).pieceEnds) ↔
        (p = (diagram w).node c 5 ∨ p = (diagram w).node c 4) ∨
          (p = (diagram w).node c 7 ∨ p = (diagram w).node c 6) := fun p => by
      simp [mem_pairEnds, DrawnDiagram.pieceEnds, DrawnDiagram.pieceTail,
        DrawnDiagram.pieceHead, ladderSource, ladderTarget]
    have ends2 : ∀ p, p ∈ pairEnds
        (({.inr (c, 2)} : Finset (diagram w).Piece).image (diagram w).pieceEnds) ↔
        (p = (diagram w).node c 4 ∨ p = (diagram w).node c 7) := fun p => by
      simp [mem_pairEnds, DrawnDiagram.pieceEnds, DrawnDiagram.pieceTail,
        DrawnDiagram.pieceHead, ladderSource, ladderTarget]
    by_cases h₁ : S {x₀}
    · have h3 : Sum.inr (c, 3) ∈ U := (hmemU 3).2 (by simpa using h₁)
      have p₅ := mem 3 h3 ((diagram w).node c 5) (Sym2.mem_mk_left _ _)
      have p₆ := mem 3 h3 ((diagram w).node c 6) (Sym2.mem_mk_right _ _)
      by_cases h₃ : S {y₀}
      · have h2 : Sum.inr (c, 2) ∈ U := (hmemU 2).2 (by simpa using h₃)
        have p₄ := mem 2 h2 ((diagram w).node c 4) (Sym2.mem_mk_left _ _)
        have p₇ := mem 2 h2 ((diagram w).node c 7) (Sym2.mem_mk_right _ _)
        simp only [hE, h₁, h₃, if_true, not_true_eq_false, and_false, if_false,
          Finset.union_empty]
        refine Finset.union_eq_left.2 fun p hp => ?_
        rcases (ends45 p).1 hp with (rfl | rfl) | (rfl | rfl) <;> assumption
      · simp only [hE, h₁, h₃, if_true, not_false_eq_true, and_self]
        ext p
        rw [Finset.image_union, pairEnds_union]
        simp only [Finset.mem_union, ends45, ends2, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl))
          exacts [Or.inl h, Or.inl p₅, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl p₆,
            Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
        · rintro (h | h | h)
          exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
    · simp [hE, h₁, pairEnds]
  have hnew : S {x₀} ∧ ¬ S {y₀} →
      (diagram w).node c 4 ∉ pairEnds (U.image (diagram w).pieceEnds) ∧
        (diagram w).node c 7 ∉ pairEnds (U.image (diagram w).pieceEnds) := by
    rintro ⟨-, h₃⟩
    have key : ∀ (t : Fin 4) (p : ℝ × ℝ), p = ptPos w (.inr (c, t)) →
        (∀ k : Fin 8, ((ladderSource k).1 = t.1 + 4 ∨ (ladderTarget k).1 = t.1 + 4) →
          ¬ S (![{y₀}, {x₀}, {y₀}, {x₀}, ∅, ∅, {x₀}, {y₀}] k)) →
        p ∉ pairEnds (U.image (diagram w).pieceEnds) := by
      rintro t p rfl hk hp
      obtain ⟨_, he, hp⟩ := mem_pairEnds.1 hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      have hSx := (Finset.mem_filter.1 hx).2
      rcases Sym2.mem_iff.1 hp with h | h
      · rw [pieceTail_eq] at h
        obtain ⟨k, hks, hk'⟩ := (exists_tail_inner c t fun z => z = x).1
          ⟨x, (ptPos_injective w h).symm, rfl⟩
        rw [← hk', gsq] at hSx
        exact hk k (Or.inl hks) hSx
      · rw [pieceHead_eq] at h
        obtain ⟨k, hks, hk'⟩ := (exists_head_inner c t fun z => z = x).1
          ⟨x, (ptPos_injective w h).symm, rfl⟩
        rw [← hk', gsq] at hSx
        exact hk k (Or.inr hks) hSx
    refine ⟨key 0 _ (ptPos_ladderPt w c 4).symm fun k hk => ?_,
      key 3 _ (ptPos_ladderPt w c 7).symm fun k hk => ?_⟩ <;>
      fin_cases k <;> simp [ladderSource, ladderTarget] at hk <;> simp [h₀, h₃]
  have h47 : (diagram w).node c 4 ≠ (diagram w).node c 7 := fun h => by
    rw [← ptPos_ladderPt w c 4, ← ptPos_ladderPt w c 7] at h
    simpa [ladderPt] using ptPos_injective w h
  have hne45 : (.inr (c, 4) : (diagram w).Piece) ≠ .inr (c, 5) := fun h =>
    absurd (congrArg (fun z => z.2) (Sum.inr_injective h) : (4 : Fin 8) = 5) (by decide)
  have hne2 : (.inr (c, 2) : (diagram w).Piece) ∉
      ({.inr (c, 4), .inr (c, 5)} : Finset (diagram w).Piece) := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact absurd (congrArg (fun z => z.2) (Sum.inr_injective h) : (2 : Fin 8) = 4) (by decide)
    · exact absurd (congrArg (fun z => z.2) (Sum.inr_injective (Finset.mem_singleton.1 h)) :
        (2 : Fin 8) = 5) (by decide)
  rw [hsel]
  unfold pairEuler at hbase ⊢
  rw [hends, Finset.card_image_of_injOn (f := (diagram w).pieceEnds) fun p hp q hq e =>
    (diagram w).piece_eq_of_ends (hvalid p hp) (hvalid q hq) e, Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_image_of_injOn (f := (diagram w).pieceEnds) fun p hp q hq e =>
    (diagram w).piece_eq_of_ends (hvalid p (Finset.mem_union_left _ hp))
      (hvalid q (Finset.mem_union_left _ hq)) e] at hbase
  by_cases h₁ : S {x₀} <;> by_cases h₃ : S {y₀}
  · simp only [hE, h₁, h₃, not_true_eq_false, and_false, and_self, if_true, if_false,
      Finset.union_empty]
    rw [Finset.card_pair hne45]
    push_cast
    linarith
  · obtain ⟨n₄, n₇⟩ := hnew ⟨h₁, h₃⟩
    simp only [hE, h₁, h₃, not_false_eq_true, and_self, and_false, if_true, if_false]
    rw [Finset.card_union_of_disjoint (by simp [n₄, n₇]),
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hne2), Finset.card_pair h47,
      Finset.card_pair hne45,
      Finset.card_singleton]
    push_cast
    linarith
  all_goals
    simp only [hE, h₁, h₃, false_and, if_false, Finset.union_empty, Finset.card_empty]
    push_cast
    linarith

variable {s t : (diagram w).State} {c : Fin w.length} {P : Fin 4 → ℝ × ℝ}
  {hs : IsSquareStep ((diagram w).resolution s) ((diagram w).resolution t) P}
  {a : LevelColouring w N s} {b : LevelColouring w N t} {y : Colouring N (membraneFoam hs)}
  (hP : (diagram w).IsSquareOf c P) (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
  (hne : wide w t c ≠ wide w s c)
  (hb : (FoamBetween.membrane hs).bottomPigments y = (levelColouringEquiv w N s a).1)
  (ht : (FoamBetween.membrane hs).topPigments y = (levelColouringEquiv w N t b).1)

include hP hoff hne hb ht in
open Classical in
/-- The surfaces that a condition on pigments selects. -/
theorem eulerChar_select_step {S : Finset (Fin N) → Prop} (h₀ : ¬ S ∅)
    (h₂ : S {a.1 c.castSucc (hi w c), a.1 c.castSucc (lo w c)} ↔
      ¬ (S {a.1 c.castSucc (lo w c)} ↔ S {a.1 c.castSucc (hi w c)}))
    (hzero : ∀ (r : (diagram w).State) (a : LevelColouring w N r),
      ((diagram w).resolution r).eulerOf
        (Finset.univ.filter fun e => S ((levelColouringEquiv w N r a).1 e)) = 0) :
    eulerChar (membraneFoam hs).vertex (Finset.univ.filter fun T => S (y.pigments T)) =
      if S {a.1 c.castSucc (lo w c)} ∧ S {a.1 c.castSucc (hi w c)} then -1 else 0 := by
  have hab := levels_eq_of_membrane hoff hb ht
  obtain ⟨hkeep, -⟩ := straight_of_levels_eq hne hab
  rw [(diagram w).eulerChar_step y (membranePigment_eq hoff hne hb ht) hP h₀, hb, ht,
    pieceColour_levelColouringEquiv, pieceColour_levelColouringEquiv, hab]
  unfold DrawnDiagram.stepSelection
  cases hws : wide w s c
  · have hwt : wide w t c = true := by simpa [hws] using hne
    convert pairEuler_square hoff hws hwt a hkeep h₀ h₂ (hzero s a) using 4
  · have hwt : wide w t c = false := by simpa [hws] using hne
    have h := pairEuler_square (u := t) (v := s) (fun d hd => (hoff d hd).symm) hwt hws b
      (by rw [hab]; exact hkeep) h₀ (by rw [hab]; exact h₂) (hzero t b)
    simp only [hab] at h
    convert h using 4
    exact Finset.filter_congr fun x _ => or_left_comm

include hP hoff hne hb ht in
/-- The monochrome surfaces of a step have Euler characteristic zero. -/
theorem eulerChar_monochrome_step (i : Fin N) :
    eulerChar (membraneFoam hs).vertex (y.monochrome i) = 0 := by
  classical
  obtain ⟨-, hd⟩ := straight_of_levels_eq hne (levels_eq_of_membrane hoff hb ht)
  have h := eulerChar_select_step hP hoff hne hb ht (S := fun T => i ∈ T) (Finset.notMem_empty i)
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind) fun r a => by
      convert (isPieceColouring_pieceColour a.2).isColouring.eulerOf_monochrome i
      rfl
  rw [if_neg fun h => hd ((Finset.mem_singleton.1 h.1).symm.trans (Finset.mem_singleton.1 h.2))]
    at h
  convert h using 2
  unfold Colouring.monochrome
  congr!

include hP hoff hne hb ht in
open Classical in
/-- Of the bichrome surfaces of a step that of the two colours at the letter has Euler
characteristic minus one, the others zero. -/
theorem eulerChar_bichrome_step {i j : Fin N} (hij : i ≠ j) :
    eulerChar (membraneFoam hs).vertex (y.bichrome i j) =
      if Vinyl.IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) ∨
          Vinyl.IsPositiveAt j i (w.get c).1.1 (a.1 c.castSucc) then -1 else 0 := by
  obtain ⟨-, hd⟩ := straight_of_levels_eq hne (levels_eq_of_membrane hoff hb ht)
  have h := eulerChar_select_step hP hoff hne hb ht (S := fun T => ¬ (i ∈ T ↔ j ∈ T))
    (fun h => h (iff_of_false (Finset.notMem_empty i) (Finset.notMem_empty j)))
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind) fun r a => by
      convert PlaneWeb.eulerOf_bichrome (isPieceColouring_pieceColour a.2).isColouring i j using 3
      all_goals rfl
  convert h using 1
  · congr 1
    unfold Colouring.bichrome
    congr!
  · simp only [isPositiveAt_iff, Finset.mem_singleton]
    split_ifs <;> grind

end BraidDrawing

end GlFoam
