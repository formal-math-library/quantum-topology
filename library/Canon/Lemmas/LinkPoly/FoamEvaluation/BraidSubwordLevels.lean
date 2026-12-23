/-
Colourings of a resolution as colourings of the word of its thick edges.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSmoothRuns
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidColouringWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebStates
import Mathlib.Data.List.Sort

/-!
# Levels of a subword

When exactly the letters of a subword get thick edges, the colours at the levels of a resolution
change only there.  So they restrict to the colours at the levels of the subword with all edges
thick, with the same choices, the same events and the same gauge signs, and every colouring of
that web arises once.

* `GlFoam.BraidDrawing.fullState`, `GlFoam.BraidDrawing.wideSubword`: the subword with all edges
  thick.
* `GlFoam.BraidDrawing.IsSubword.restrict`, `GlFoam.BraidDrawing.IsSubword.restrict_bijective`:
  the restricted colours.
* `GlFoam.BraidDrawing.IsSubword.colouringEvents_eq`: the events.
-/

namespace GlFoam

namespace BraidDrawing

open Vinyl

variable {m N : ℕ} {v w : List (Fin (m - 1) × Bool)} {ι : Fin v.length → Fin w.length}
  {r : (diagram w).State}

/-- All letters get thick edges. -/
def fullState (v : List (Fin (m - 1) × Bool)) : (diagram v).State :=
  (stateEquiv v).symm fun _ => true

/-- In the full state every letter has a thick edge. -/
@[simp]
theorem wide_fullState (v : List (Fin (m - 1) × Bool)) : wide v (fullState v) = fun _ => true :=
  (stateEquiv v).apply_symm_apply fun _ => true

/-- The letters with thick edges, as generators. -/
def wideSubword (w : List (Fin (m - 1) × Bool)) (r : (diagram w).State) :
    List (Fin (m - 1) × Bool) :=
  ((List.finRange w.length).filter (wide w r)).map fun c => ((w.get c).1, true)

/-- The word of all thick edges is the word. -/
theorem wideWord_fullState (v : List (Fin (m - 1) × Bool)) :
    wideWord v (fullState v) = (List.finRange v.length).map fun k => (v.get k).1.1 := by
  simp [wideWord, presentLetters]

/-- Resolutions with one word of thick edges have one subword. -/
theorem wideSubword_congr {w' : List (Fin (m - 1) × Bool)} {r' : (diagram w').State}
    (h : wideWord w r = wideWord w' r') : wideSubword w r = wideSubword w' r' := by
  have inj : Function.Injective fun x : Fin (m - 1) => x.1 := Fin.val_injective
  have key : ((List.finRange w.length).filter (wide w r)).map (fun c => (w.get c).1) =
      ((List.finRange w'.length).filter (wide w' r')).map fun c => (w'.get c).1 := by
    refine List.map_injective_iff.2 inj ?_
    simpa only [wideWord, presentLetters, List.map_map, Function.comp_def] using h
  simpa only [wideSubword, List.map_map, Function.comp_def] using
    congrArg (List.map fun x => (x, true)) key

/-- The subword is read at the letters with thick edges. -/
theorem exists_wideIndex (w : List (Fin (m - 1) × Bool)) (r : (diagram w).State) :
    ∃ ι : Fin (wideSubword w r).length → Fin w.length, IsSubword (wideSubword w r) w ι ∧
      ∀ c, wide w r c = true ↔ c ∈ Set.range ι := by
  let F := (List.finRange w.length).filter (wide w r)
  have hF : (wideSubword w r).length = F.length := List.length_map _
  have hlt : List.Pairwise (· < ·) F := (List.pairwise_lt_finRange _).filter _
  refine ⟨fun k => F.get (Fin.cast hF k), ⟨?_, fun k => ?_⟩, fun c => ?_⟩
  · intro k k' hk
    exact List.pairwise_iff_get.1 hlt _ _ hk
  · exact (congrArg Prod.fst (List.getElem_map (fun c => ((w.get c).1, true)) (h := k.2))).symm
  · constructor
    · intro hc
      obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_filter.2 ⟨List.mem_finRange c, hc⟩ : c ∈ F)
      exact ⟨Fin.cast hF.symm i, by simpa using hi⟩
    · rintro ⟨k, rfl⟩
      exact (List.mem_filter.1 (List.get_mem F (Fin.cast hF k))).2

/-- The level of `w` at a level of the subword. -/
def levelMap (ι : Fin v.length → Fin w.length) : Fin (v.length + 1) → Fin (w.length + 1) :=
  Fin.cases 0 fun k => (ι k).succ

/-- Across smooth letters the colours at the levels stay. -/
theorem eq_of_smooth {a : Fin (w.length + 1) → Fin m → Fin N} (ha : IsLevelColouring w N r a) :
    ∀ {x y : Fin (w.length + 1)}, x ≤ y →
      (∀ c : Fin w.length, x ≤ c.castSucc → c.castSucc < y → wide w r c = false) → a y = a x := by
  intro x y
  induction y using Fin.induction with
  | zero => intro hxy _; rw [le_antisymm hxy (Fin.zero_le x)]
  | succ c ih =>
    intro hxy hsm
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rfl
    have hxc : x ≤ c.castSucc := Fin.le_castSucc_iff.2 hlt
    have h := ha.2 c
    rw [hsm c hxc (Fin.castSucc_lt_succ ..)] at h
    simp only [Bool.false_eq_true, if_false] at h
    rw [h]
    exact ih hxc fun d h₁ h₂ => hsm d h₁ (h₂.trans (Fin.castSucc_lt_succ ..))

namespace IsSubword

variable (h : IsSubword v w ι) (hr : ∀ c, wide w r c = true ↔ c ∈ Set.range ι)

include h

/-- The letters of the subword follow the level of an earlier one. -/
theorem levelMap_le (k : Fin v.length) : levelMap ι k.castSucc ≤ (ι k).castSucc := by
  obtain ⟨k, hk⟩ := k
  rcases k with - | k
  · exact Fin.zero_le _
  · exact Fin.castSucc_lt_iff_succ_le.1 (Fin.castSucc_lt_castSucc_iff.2
      (h.strictMono (show (⟨k, by omega⟩ : Fin v.length) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)))

include hr

/-- Between a level and the next kept letter the colours stay. -/
theorem eq_levelMap (a : LevelColouring w N r) {l : Fin (v.length + 1)}
    {y : Fin (w.length + 1)} (hly : levelMap ι l ≤ y)
    (hy : ∀ k : Fin v.length, l ≤ k.castSucc → y ≤ (ι k).castSucc) :
    a.1 y = a.1 (levelMap ι l) := by
  refine eq_of_smooth a.2 hly fun c h₁ h₂ => ?_
  by_contra hc
  obtain ⟨k, rfl⟩ := (hr c).1 (by simpa using hc)
  rcases le_or_gt l k.castSucc with hlk | hlk
  · exact absurd (hy k hlk) (not_le.2 h₂)
  · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hlk)
    have hle : ι k ≤ ι l' := h.strictMono.monotone (Fin.castSucc_lt_succ_iff.1 hlk)
    simp only [levelMap, Fin.cases_succ, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h₁ hle
    omega

/-- The colours above a kept letter. -/
theorem castSucc_eq_levelMap (a : LevelColouring w N r) (k : Fin v.length) :
    a.1 (ι k).castSucc = a.1 (levelMap ι k.castSucc) :=
  h.eq_levelMap hr a (h.levelMap_le k) fun _ hk' =>
    Fin.castSucc_le_castSucc_iff.2 (h.strictMono.monotone (Fin.castSucc_le_castSucc_iff.1 hk'))

/-- The colours at the levels of the subword. -/
def restrict (a : LevelColouring w N r) : LevelColouring v N (fullState v) :=
  ⟨fun l => a.1 (levelMap ι l), by
    refine ⟨?_, fun k => ?_⟩
    · show a.1 (levelMap ι (Fin.last v.length)) = a.1 (levelMap ι 0)
      refine (h.eq_levelMap hr a (Fin.le_last _) fun k hk => ?_).symm.trans a.2.1
      exact absurd hk (not_le.2 (Fin.castSucc_lt_last k))
    · have := a.2.2 (ι k)
      rw [(hr (ι k)).2 ⟨k, rfl⟩, (h.lo_hi k).1, (h.lo_hi k).2, h.castSucc_eq_levelMap hr a k]
        at this
      simpa [levelMap] using this⟩

/-- The letters with thick edges are those of the subword. -/
theorem filter_wide :
    (List.finRange w.length).filter (wide w r) = (List.finRange v.length).map ι :=
  List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_finRange _).filter _)
    ((List.pairwise_lt_finRange _).map ι fun _ _ hk => h.strictMono hk)
    fun c => by simp [hr c]

/-- The words of thick edges agree. -/
theorem wideWord_eq : wideWord v (fullState v) = wideWord w r := by
  rw [wideWord_fullState, wideWord, presentLetters, h.filter_wide hr, List.map_map]
  exact List.map_congr_left fun k _ => (congrArg Fin.val (h.letter k)).symm

/-- The restricted colours have the choices of the colours. -/
theorem choicesOf_restrict (a : LevelColouring w N r) :
    choicesOf (wide v (fullState v)) (h.restrict hr a).1 = choicesOf (wide w r) a.1 := by
  rw [choicesOf, choicesOf, h.filter_wide hr, wide_fullState, List.filter_true, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  exact Bool.eq_iff_iff.2 (by
    simp [restrict, levelMap, h.castSucc_eq_levelMap hr a k]
    exact decide_eq_true_iff)

/-- Restriction is a bijection of the colours at the levels. -/
theorem restrict_bijective :
    Function.Bijective (fun a : LevelColouring w N r => h.restrict hr a) := by
  have hval : ∀ a : LevelColouring w N r,
      (toChoice v N (fullState v) (h.restrict hr a)).1 = (toChoice w N r a).1 := fun a =>
    Prod.ext rfl (h.choicesOf_restrict hr a)
  constructor
  · intro a b hab
    refine (toChoice_bijective w N r).1 (Subtype.ext ?_)
    rw [← hval, ← hval, show h.restrict hr a = h.restrict hr b from hab]
  · intro b
    obtain ⟨a, ha⟩ := (toChoice_bijective w N r).2
      ⟨(toChoice v N (fullState v) b).1, by
        rw [← h.wideWord_eq hr]; exact (toChoice v N (fullState v) b).2⟩
    exact ⟨a, (toChoice_bijective v N (fullState v)).1 (Subtype.ext ((hval a).trans
      (congrArg Subtype.val ha)))⟩

/-- The events are those of the subword, at its letters. -/
theorem colouringEvents_eq (a : LevelColouring w N r) (i j : Fin N) :
    colouringEvents w N r a i j = Vinyl.mapEvents (fun x => (ι x.1, x.2))
      (colouringEvents v N (fullState v) (h.restrict hr a) i j) := by
  rw [colouringEvents, colouringEvents, ← levelEvents_relabel, h.choicesOf_restrict hr a]
  congr 1
  simp only [labelledWord, h.filter_wide hr, wide_fullState, List.filter_true, List.map_map]
  exact List.map_congr_left fun k _ => Prod.ext (congrArg Fin.val (h.letter k) :) rfl

/-- The signs of the gauges agree. -/
theorem choiceGauge_eq (a : LevelColouring w N r) (i j : Fin N) :
    choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1) =
      choiceGauge i j (labelledWord v (fullState v)) ((h.restrict hr a).1 0)
        (choicesOf (wide v (fullState v)) (h.restrict hr a).1) := by
  rw [choiceGauge_eq_word i j (labelledWord w r), choiceGauge_eq_word i j (labelledWord v _),
    map_fst_labelledWord, map_fst_labelledWord, h.wideWord_eq hr, h.choicesOf_restrict hr a]
  rfl

end IsSubword

end BraidDrawing

end GlFoam
