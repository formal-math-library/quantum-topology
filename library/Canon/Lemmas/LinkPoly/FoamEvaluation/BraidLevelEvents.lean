/-
The crossings of a coloured resolution of a drawn braid closure as events of its word.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.PlaneCrossings
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderOrientation
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenCircles

/-!
# Events as points of the web

In a coloured resolution of a drawn braid closure two pigments part and meet only at the two ends
of thick edges.  With the clockwise sense they go up through the split point of a letter at which
the level below is positive for them and down through the merge point of one at which the level
above is.  These are the events of the word of thick edges, so the references that join the `n`th
up to the `n`th down are references of the coloured web.

* `GlFoam.BraidDrawing.eventPoint`: the point of a labelled event.
* `GlFoam.BraidDrawing.upCrossings_resolution`, `GlFoam.BraidDrawing.downCrossings_resolution`:
  the crossings of a coloured resolution.
* `GlFoam.BraidDrawing.levelRefs`, `GlFoam.BraidDrawing.isLevelReference_levelRefs`: the
  references of a pair of pigments.
-/

namespace GlFoam

/-- Two lists of equal length without repetitions give references between their points. -/
theorem isLevelReference_zip {U D : List (ℝ × ℝ)} (hl : U.length = D.length) (hU : U.Nodup)
    (hD : D.Nodup) :
    IsLevelReference (U.zip D).toFinset {p | p ∈ U} {p | p ∈ D} := by
  have h₁ : (U.zip D).map Prod.fst = U := List.map_fst_zip hl.le
  have h₂ : (U.zip D).map Prod.snd = D := List.map_snd_zip hl.ge
  refine ⟨?_, ?_, fun p => ?_, fun p => ?_⟩
  · intro x hx y hy e
    exact List.inj_on_of_nodup_map (h₁ ▸ hU) (by simpa using hx) (by simpa using hy) e
  · intro x hx y hy e
    exact List.inj_on_of_nodup_map (h₂ ▸ hD) (by simpa using hx) (by simpa using hy) e
  · show p ∈ U ↔ _
    conv_lhs => rw [← h₁]
    simp
  · show p ∈ D ↔ _
    conv_lhs => rw [← h₂]
    simp

/-- The points of the events that go one way. -/
theorem mem_eventPoints {α : Type*} (up : Bool) (x : α) :
    ∀ L : List (Bool × α), x ∈ eventPoints up L ↔ (up, x) ∈ L
  | [] => by simp [eventPoints]
  | (b, y) :: L => by
    simp only [eventPoints, List.mem_cons, Prod.mk.injEq]
    split_ifs with h <;> simp [mem_eventPoints up x L, h, Ne.symm]

/-- The points of the events that go one way repeat only if an event does. -/
theorem nodup_eventPoints {α : Type*} (up : Bool) :
    ∀ L : List (Bool × α), L.Nodup → (eventPoints up L).Nodup
  | [], _ => by simp [eventPoints]
  | (b, y) :: L, h => by
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.1 h
    simp only [eventPoints]
    split_ifs with hb
    · refine List.nodup_cons.2 ⟨fun hy => h₁ ?_, nodup_eventPoints up L h₂⟩
      exact hb ▸ (mem_eventPoints up y L).1 hy
    · exact nodup_eventPoints up L h₂

namespace Vinyl

variable {k : ℕ} {K α : Type*} [DecidableEq K] (i j : K)

/-- The events of a strand are those of its letters. -/
theorem rankEvents_choicesOf (r : ℕ) : ∀ {n : ℕ} (pos : Fin n → ℕ) (wd : Fin n → Bool)
    (f : Fin n → α) (a : Fin (n + 1) → Fin k → K), (∀ c, pos c + 1 < k) →
    (∀ c, IsStep pos wd c (a c.castSucc) (a c.succ)) →
    rankEvents i j r (((List.finRange n).filter wd).map fun c => (pos c, f c)) (a 0)
        (choicesOf wd a) =
      ((List.finRange n).filter wd).flatMap fun c =>
        letterEvents i j r (pos c, f c) (a c.castSucc) (a c.succ)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, pos, wd, f, a, hp, ha => by
    have ih := rankEvents_choicesOf r (fun c => pos c.succ) (fun c => wd c.succ)
      (fun c => f c.succ) (fun l => a l.succ) (fun c => hp c.succ) fun c => ha c.succ
    rw [choicesOf_succ, filter_finRange_succ]
    cases hw : wd 0
    · have h₀ : a 1 = a 0 := by simpa [IsStep, hw] using ha 0
      simp only [Bool.false_eq_true, if_false, List.map_map, List.flatMap_map]
      simp only [Fin.succ_zero_eq_one, h₀, Fin.castSucc_succ, Function.comp_def] at ih ⊢
      exact ih
    · have h₀ := (ha 0).eq_crossLevel (hp 0) hw
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h₀
      simp only [if_true, List.map_cons, List.flatMap_cons, List.map_map, List.flatMap_map,
        rankEvents, List.headD_cons, List.tail_cons, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Function.comp_def]
      simp only [Fin.succ_zero_eq_one] at ih
      erw [← h₀, ih]
      rfl

variable {n : ℕ} {pos : Fin n → ℕ} {wd : Fin n → Bool} {a : Fin (n + 1) → Fin k → K}

/-- An event is a split at a letter positive below or a merge at one positive above. -/
theorem mem_levelEvents_choicesOf (hij : i ≠ j) (hp : ∀ c, pos c + 1 < k)
    (ha : ∀ c, IsStep pos wd c (a c.castSucc) (a c.succ)) (b b' : Bool) (c : Fin n) :
    (b, c, b') ∈ levelEvents i j (((List.finRange n).filter wd).map fun d => (pos d, d)) (a 0)
        (choicesOf wd a) ↔
      b' = b ∧ wd c = true ∧
        IsPositiveAt i j (pos c) (if b then a c.succ else a c.castSucc) := by
  simp only [levelEvents, List.mem_flatMap, rankEvents_choicesOf i j _ pos wd (fun d => d) a hp ha,
    List.mem_filter, List.mem_finRange, true_and, letterEvents, List.mem_append, List.mem_range]
  constructor
  · rintro ⟨r, -, d, hd, h | h⟩ <;> split_ifs at h with hc <;>
      simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> exact ⟨rfl, hd, hc.1⟩
  · rintro ⟨rfl, hc, hpos⟩
    refine ⟨_, strandRank_lt i j hpos hij, c, hc, ?_⟩
    cases b' <;> simp at hpos <;> simp [hpos]

/-- No event is repeated. -/
theorem nodup_levelEvents_choicesOf (hp : ∀ c, pos c + 1 < k)
    (ha : ∀ c, IsStep pos wd c (a c.castSucc) (a c.succ)) :
    (levelEvents i j (((List.finRange n).filter wd).map fun d => (pos d, d)) (a 0)
      (choicesOf wd a)).Nodup := by
  have hmem : ∀ r e, e ∈ rankEvents i j r (((List.finRange n).filter wd).map fun d => (pos d, d))
      (a 0) (choicesOf wd a) →
      strandRank i (pos e.2.1) (if e.1 then a e.2.1.succ else a e.2.1.castSucc) = r := by
    intro r e he
    rw [rankEvents_choicesOf i j r pos wd (fun d => d) a hp ha] at he
    simp only [List.mem_flatMap, letterEvents, List.mem_append] at he
    obtain ⟨d, -, h | h⟩ := he <;> split_ifs at h with hc <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h <;> simp [hc.2]
  rw [levelEvents, List.nodup_flatMap]
  refine ⟨fun r _ => ?_, (List.nodup_range (n := k)).imp fun {r r'} hne e he he' =>
    hne ((hmem r e he).symm.trans (hmem r' e he'))⟩
  rw [rankEvents_choicesOf i j r pos wd (fun d => d) a hp ha, List.nodup_flatMap]
  refine ⟨fun d _ => ?_, ((List.nodup_finRange n).filter _).imp fun {d d'} hne e he he' =>
    hne ?_⟩
  · simp only [letterEvents]
    split_ifs <;> simp
  · simp only [letterEvents, List.mem_append] at he he'
    rcases he with h | h <;> rcases he' with h' | h' <;> split_ifs at h h' <;>
      simp_all [Prod.ext_iff]

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (N : ℕ) (r : (diagram w).State)

/-- The thick edges of a resolution, labelled by their letters. -/
def labelledWord : List (ℕ × Fin w.length) :=
  ((List.finRange w.length).filter (wide w r)).map fun c => ((w.get c).1.1, c)

/-- Without labels it is the word of thick edges. -/
theorem map_fst_labelledWord : (labelledWord w r).map Prod.fst = wideWord w r := by
  simp [labelledWord, wideWord, presentLetters, Function.comp_def]

/-- The point of an event: the merge or the split point of its letter. -/
noncomputable def eventPoint (x : Fin w.length × Bool) : ℝ × ℝ :=
  ptPos w (.inr (x.1, if x.2 then 3 else 0))

/-- Different events have different points. -/
theorem eventPoint_injective : Function.Injective (eventPoint w) := by
  rintro ⟨c, b⟩ ⟨c', b'⟩ h
  have := ptPos_injective w h
  cases b <;> cases b' <;> simp_all

variable {w N r} {a : LevelColouring w N r} {i j : Fin N}

/-- A point at which two pieces start, or end, is an end of a thick edge. -/
theorem eq_of_two_pieces {P : Pt w} {x y : (diagram w).Piece}
    (hx : (diagram w).pieceThickness r x ≠ 0) (hy : (diagram w).pieceThickness r y ≠ 0)
    (hne : x ≠ y) :
    (tailPt w x = P → tailPt w y = P → ∃ c, wide w r c = true ∧ P = .inr (c, 3) ∧
      (x = .inr (c, 5) ∧ y = .inr (c, 7) ∨ x = .inr (c, 7) ∧ y = .inr (c, 5))) ∧
    (headPt w x = P → headPt w y = P → ∃ c, wide w r c = true ∧ P = .inr (c, 0) ∧
      (x = .inr (c, 0) ∧ y = .inr (c, 4) ∨ x = .inr (c, 4) ∧ y = .inr (c, 0))) := by
  constructor <;> intro hPx hPy
  all_goals rcases P with e | ⟨c, t⟩
  · exact absurd ((existsUnique_tail w r e).unique ⟨hPx, hx⟩ ⟨hPy, hy⟩) hne
  · rcases x with f | ⟨d, k⟩
    · simp [tailPt] at hPx
    rcases y with f | ⟨d', k'⟩
    · simp [tailPt] at hPy
    obtain ⟨rfl, hk⟩ := (ladderPt_eq_inr_iff c d _ t).1 hPx
    obtain ⟨rfl, hk'⟩ := (ladderPt_eq_inr_iff d d' _ t).1 hPy
    erw [thickness_ladder] at hx hy
    have table : ∀ k k' : Fin 8, k ≠ k' → ladderSource k = ladderSource k' →
        k = 3 ∧ k' = 4 ∨ k = 4 ∧ k' = 3 ∨
          ladderSource k = 7 ∧ (k = 5 ∧ k' = 7 ∨ k = 7 ∧ k' = 5) := by decide
    have key := table k k' (fun e => hne (by rw [e])) (Fin.ext (hk.trans hk'.symm))
    cases hw : wide w r d'
    · rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        simp [hw] at hx hy
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h7, key⟩
    · simp [hw] at hx
    · simp [hw] at hy
    refine ⟨d', hw, ?_, by rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    congr 2
    have e : (ladderSource k).1 = t.1 + 4 := hk
    rw [h7] at e
    exact Fin.ext (by show t.1 = 3; change 7 = _ at e; omega)
  · exact absurd ((existsUnique_head w r e).unique ⟨hPx, hx⟩ ⟨hPy, hy⟩) hne
  · rcases x with f | ⟨d, k⟩
    · simp [headPt] at hPx
    rcases y with f | ⟨d', k'⟩
    · simp [headPt] at hPy
    obtain ⟨rfl, hk⟩ := (ladderPt_eq_inr_iff c d _ t).1 hPx
    obtain ⟨rfl, hk'⟩ := (ladderPt_eq_inr_iff d d' _ t).1 hPy
    erw [thickness_ladder] at hx hy
    have table : ∀ k k' : Fin 8, k ≠ k' → ladderTarget k = ladderTarget k' →
        k = 3 ∧ k' = 5 ∨ k = 5 ∧ k' = 3 ∨
          ladderTarget k = 4 ∧ (k = 0 ∧ k' = 4 ∨ k = 4 ∧ k' = 0) := by decide
    have key := table k k' (fun e => hne (by rw [e])) (Fin.ext (hk.trans hk'.symm))
    cases hw : wide w r d'
    · rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        simp [hw] at hx hy
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h4, key⟩
    · simp [hw] at hx
    · simp [hw] at hy
    refine ⟨d', hw, ?_, by rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    congr 2
    have e : (ladderTarget k).1 = t.1 + 4 := hk
    rw [h4] at e
    exact Fin.ext (by show t.1 = 0; change 4 = _ at e; omega)

/-- The positions at a letter, as a condition of positivity. -/
theorem isPositiveAt_iff (c : Fin w.length) (z : Fin m → Fin N) :
    IsPositiveAt i j (w.get c).1.1 z ↔ z (lo w c) = j ∧ z (hi w c) = i :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨letter_lt w c, h⟩⟩

/-- **Splits.**  Two pigments part clockwise at the split points of the letters that are positive
below for them. -/
theorem upCrossings_resolution :
    ((diagram w).resolution r).upCrossings (toColouring w N r a).1 i j =
      {p | ∃ c, wide w r c = true ∧ IsPositiveAt i j (w.get c).1.1 (a.1 c.succ) ∧
        p = eventPoint w (c, true)} := by
  classical
  have hpt : ∀ (c : Fin w.length) (k : Fin 8),
      (diagram w).node c k = ptPos w (ladderPt w c k) :=
    fun c k => (ptPos_ladderPt w c k).symm
  ext p
  constructor
  · rintro ⟨x, y, u, hx, hy, hu, hi, hj, hturn⟩
    have hyu : y ≠ u := by
      rintro rfl
      exact not_turnsLeft_self _ _ hturn
    change (diagram w).pieceTail _ = p at hy hu
    change (diagram w).pieceHead _ = p at hx
    rw [pieceTail_eq] at hy hu
    obtain ⟨c, hc, hP, hcase⟩ := (eq_of_two_pieces ((diagram w).pieceThickness_pieceAt r y)
      ((diagram w).pieceThickness_pieceAt r u)
      fun e => hyu ((diagram w).pieceAt_injective r e)).1 rfl
        (ptPos_injective w (hu.trans hy.symm))
    have hp : p = (diagram w).node c 7 := by
      rw [← hy, hP]
      exact (hpt c 7).symm
    -- the thick edge arrives
    obtain ⟨k, hk, hkx⟩ := (exists_head_inner c 3 fun X => (diagram w).pieceAt r x = X).1
      ⟨_, ptPos_injective w (((pieceHead_eq w _).symm.trans hx).trans (hy.symm.trans
        (congrArg (ptPos w) hP))), rfl⟩
    obtain rfl : k = 2 := by fin_cases k <;> simp [ladderTarget] at hk ⊢
    have hturn' : TurnsLeft ((diagram w).pieceTail ((diagram w).pieceAt r x) - p)
        ((diagram w).pieceHead ((diagram w).pieceAt r u) - p)
        ((diagram w).pieceHead ((diagram w).pieceAt r y) - p) := hturn
    replace hi : i ∈ pieceColour w N r a.1 ((diagram w).pieceAt r y) := hi
    replace hj : j ∈ pieceColour w N r a.1 ((diagram w).pieceAt r u) := hj
    refine ⟨c, hc, ?_, hp.trans (hpt c _)⟩
    rw [hp, hkx] at hturn'
    rcases hcase with ⟨hy', hu'⟩ | ⟨hy', hu'⟩ <;> rw [hy', hu'] at hturn' <;>
      rw [hy'] at hi <;> rw [hu'] at hj
    · exact absurd ((turnsLeft_rotate _ _ _).2 hturn')
        ((diagram w).turnsLeft_node_seven c).not_swap
    · simp [pieceColour, ladderColour, hc] at hi hj
      exact (isPositiveAt_iff c _).2 ⟨hj.symm, hi.symm⟩
  · rintro ⟨c, hc, hpos, rfl⟩
    obtain ⟨hlo, hhi⟩ := (isPositiveAt_iff c _).1 hpos
    have ex : ∀ k : Fin 8, k = 2 ∨ k = 5 ∨ k = 7 →
        ∃ x, (diagram w).pieceAt r x = .inr (c, k) := fun k hk => exists_pieceAt (by
      erw [thickness_ladder]
      rcases hk with rfl | rfl | rfl <;> simp [hc])
    obtain ⟨x, hx⟩ := ex 2 (by simp)
    obtain ⟨y, hy⟩ := ex 7 (by simp)
    obtain ⟨u, hu⟩ := ex 5 (by simp)
    have hp : eventPoint w (c, true) = (diagram w).node c 7 := (hpt c 7).symm
    refine ⟨x, y, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (diagram w).pieceHead _ = _
      rw [hx, hp]; rfl
    · show (diagram w).pieceTail _ = _
      rw [hy, hp]; rfl
    · show (diagram w).pieceTail _ = _
      rw [hu, hp]; rfl
    · show i ∈ pieceColour w N r a.1 ((diagram w).pieceAt r y)
      rw [hy]
      simp [pieceColour, ladderColour, hc, hhi]
    · show j ∈ pieceColour w N r a.1 ((diagram w).pieceAt r u)
      rw [hu]
      simp [pieceColour, ladderColour, hc, hlo]
    · show TurnsLeft ((diagram w).pieceTail _ - _) ((diagram w).pieceHead _ - _)
        ((diagram w).pieceHead _ - _)
      rw [hx, hy, hu, hp]
      exact (turnsLeft_rotate _ _ _).2 ((diagram w).turnsLeft_node_seven c)

/-- **Merges.**  Two pigments meet clockwise at the merge points of the letters that are positive
above for them. -/
theorem downCrossings_resolution :
    ((diagram w).resolution r).downCrossings (toColouring w N r a).1 i j =
      {p | ∃ c, wide w r c = true ∧ IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) ∧
        p = eventPoint w (c, false)} := by
  classical
  have hpt : ∀ (c : Fin w.length) (k : Fin 8),
      (diagram w).node c k = ptPos w (ladderPt w c k) :=
    fun c k => (ptPos_ladderPt w c k).symm
  ext p
  constructor
  · rintro ⟨x, y, u, hx, hy, hu, hi, hj, hturn⟩
    have hyu : y ≠ u := by
      rintro rfl
      exact not_turnsLeft_self _ _ hturn
    change (diagram w).pieceHead _ = p at hy hu
    change (diagram w).pieceTail _ = p at hx
    rw [pieceHead_eq] at hy hu
    obtain ⟨c, hc, hP, hcase⟩ := (eq_of_two_pieces ((diagram w).pieceThickness_pieceAt r y)
      ((diagram w).pieceThickness_pieceAt r u)
      fun e => hyu ((diagram w).pieceAt_injective r e)).2 rfl
        (ptPos_injective w (hu.trans hy.symm))
    have hp : p = (diagram w).node c 4 := by
      rw [← hy, hP]
      exact (hpt c 4).symm
    obtain ⟨k, hk, hkx⟩ := (exists_tail_inner c 0 fun X => (diagram w).pieceAt r x = X).1
      ⟨_, ptPos_injective w (((pieceTail_eq w _).symm.trans hx).trans (hy.symm.trans
        (congrArg (ptPos w) hP))), rfl⟩
    obtain rfl : k = 2 := by fin_cases k <;> simp [ladderSource] at hk ⊢
    have hturn' : TurnsLeft ((diagram w).pieceHead ((diagram w).pieceAt r x) - p)
        ((diagram w).pieceTail ((diagram w).pieceAt r y) - p)
        ((diagram w).pieceTail ((diagram w).pieceAt r u) - p) := hturn
    replace hi : i ∈ pieceColour w N r a.1 ((diagram w).pieceAt r y) := hi
    replace hj : j ∈ pieceColour w N r a.1 ((diagram w).pieceAt r u) := hj
    refine ⟨c, hc, ?_, hp.trans (hpt c _)⟩
    rw [hp, hkx] at hturn'
    rcases hcase with ⟨hy', hu'⟩ | ⟨hy', hu'⟩ <;> rw [hy', hu'] at hturn' <;>
      rw [hy'] at hi <;> rw [hu'] at hj
    · simp [pieceColour, ladderColour, hc] at hi hj
      exact (isPositiveAt_iff c _).2 ⟨hj.symm, hi.symm⟩
    · exact absurd ((turnsLeft_rotate _ _ _).1 hturn')
        ((diagram w).turnsLeft_node_four c).not_swap
  · rintro ⟨c, hc, hpos, rfl⟩
    obtain ⟨hlo, hhi⟩ := (isPositiveAt_iff c _).1 hpos
    have ex : ∀ k : Fin 8, k = 0 ∨ k = 2 ∨ k = 4 →
        ∃ x, (diagram w).pieceAt r x = .inr (c, k) := fun k hk => exists_pieceAt (by
      erw [thickness_ladder]
      rcases hk with rfl | rfl | rfl <;> simp [hc])
    obtain ⟨x, hx⟩ := ex 2 (by simp)
    obtain ⟨y, hy⟩ := ex 0 (by simp)
    obtain ⟨u, hu⟩ := ex 4 (by simp)
    have hp : eventPoint w (c, false) = (diagram w).node c 4 := (hpt c 4).symm
    refine ⟨x, y, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (diagram w).pieceTail _ = _
      rw [hx, hp]; rfl
    · show (diagram w).pieceHead _ = _
      rw [hy, hp]; rfl
    · show (diagram w).pieceHead _ = _
      rw [hu, hp]; rfl
    · show i ∈ pieceColour w N r a.1 ((diagram w).pieceAt r y)
      rw [hy]
      simp [pieceColour, ladderColour, hc, hhi]
    · show j ∈ pieceColour w N r a.1 ((diagram w).pieceAt r u)
      rw [hu]
      simp [pieceColour, ladderColour, hc, hlo]
    · show TurnsLeft ((diagram w).pieceHead _ - _) ((diagram w).pieceTail _ - _)
        ((diagram w).pieceTail _ - _)
      rw [hx, hy, hu, hp]
      exact (turnsLeft_rotate _ _ _).1 ((diagram w).turnsLeft_node_four c)

variable (w N r a i j)

/-- The events of two pigments in a coloured resolution. -/
def colouringEvents : List (Bool × Fin w.length × Bool) :=
  levelEvents i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1)

/-- The references of two pigments: the `n`th up with the `n`th down. -/
noncomputable def levelRefs : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (((eventPoints true (colouringEvents w N r a i j)).map (eventPoint w)).zip
    ((eventPoints false (colouringEvents w N r a i j)).map (eventPoint w))).toFinset

/-- **References of a coloured resolution.**  The references of the events join its splits to its
merges. -/
theorem isLevelReference_levelRefs (hij : i ≠ j) :
    IsLevelReference (levelRefs w N r a i j)
      (((diagram w).resolution r).upCrossings (toColouring w N r a).1 i j)
      (((diagram w).resolution r).downCrossings (toColouring w N r a).1 i j) := by
  have hstep := fun c => (isStep_iff w N r c _ _).2 (a.2.2 c)
  have hclosed : bottomLevel ((labelledWord w r).map Prod.fst) (a.1 0)
      (choicesOf (wide w r) a.1) = a.1 0 := by
    rw [map_fst_labelledWord]
    exact (bottomLevel_choicesOf (fun c => (w.get c).1.1) (wide w r) (letter_lt w) a.1
      hstep).1.trans a.2.1
  have hnd := nodup_levelEvents_choicesOf i j (letter_lt w) hstep
  have hmem := mem_levelEvents_choicesOf i j hij (letter_lt w) hstep
  rw [upCrossings_resolution, downCrossings_resolution]
  have key : ∀ b : Bool,
      {p | ∃ c, wide w r c = true ∧ IsPositiveAt i j (w.get c).1.1
          (if b then a.1 c.succ else a.1 c.castSucc) ∧ p = eventPoint w (c, b)} =
        {p | p ∈ (eventPoints b (colouringEvents w N r a i j)).map (eventPoint w)} := by
    intro b
    ext p
    simp only [Set.mem_ofPred_eq, List.mem_map, mem_eventPoints, colouringEvents, labelledWord]
    constructor
    · rintro ⟨c, hc, hp, rfl⟩
      exact ⟨(c, b), (hmem b b c).2 ⟨rfl, hc, hp⟩, rfl⟩
    · rintro ⟨⟨c, b'⟩, h, rfl⟩
      obtain ⟨rfl, hc, hp⟩ := (hmem b b' c).1 h
      exact ⟨c, hc, hp, rfl⟩
  have k₁ := key true
  have k₂ := key false
  simp only [if_true, Bool.false_eq_true, if_false] at k₁ k₂
  rw [k₁, k₂]
  refine isLevelReference_zip ?_ ((nodup_eventPoints _ _ hnd).map (eventPoint_injective w))
    ((nodup_eventPoints _ _ hnd).map (eventPoint_injective w))
  simpa [colouringEvents] using length_eventPoints_levelEvents i j hij hclosed

end BraidDrawing

end GlFoam
