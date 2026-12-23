/-
A web cut at levels.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepOrder
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamPieces
import Mathlib.Data.List.GetD

/-!
# Webs cut at levels

Given increasing heights among which are those of all end points, every segment of a web is cut
at those between its ends.  The pieces join consecutive levels and form a subdivision of the web.

## Main definitions

* `GlFoam.PlaneWeb.pointAt`: the point of a segment, or of its line, at a height.
* `GlFoam.PlaneWeb.cut`: the web cut at levels.

## Main results

* `GlFoam.PlaneWeb.isSubdivision_cut`: it is a subdivision.
-/

namespace GlFoam

namespace PlaneWeb

variable (Γ : PlaneWeb) (ε : ℝ)

/-- The point of a segment, or of its line, at the height `c`. -/
noncomputable def pointAt (c : ℝ) (e : Fin Γ.numEdges) : ℝ × ℝ :=
  (Γ.abscissa ε c e, c + ε * Γ.abscissa ε c e)

/-- The height `c` is one of the segment. -/
def InRange (c : ℝ) (e : Fin Γ.numEdges) : Prop :=
  c ∈ Set.uIcc (level ε (Γ.tail e)) (level ε (Γ.head e))

/-- The levels contain all heights of end points, in increasing order. -/
structure IsCutting (Lev : List ℝ) : Prop where
  /-- The levels increase. -/
  sorted : Lev.Pairwise (· < ·)
  /-- The height of every end point is a level. -/
  cover : ∀ p ∈ Γ.points, level ε p ∈ Lev

open Classical in
/-- The pieces: a segment and a pair of consecutive levels, both of it. -/
abbrev CutPiece (Lev : List ℝ) : Type :=
  {x : Fin Γ.numEdges × Fin (Lev.length - 1) //
    Γ.InRange ε (Lev.getD x.2 0) x.1 ∧ Γ.InRange ε (Lev.getD (x.2 + 1) 0) x.1}

/-- The start of a piece: the lower end if its segment runs up. -/
noncomputable def pieceStart {Lev : List ℝ} (x : Γ.CutPiece ε Lev) : ℝ × ℝ :=
  if level ε (Γ.tail x.1.1) < level ε (Γ.head x.1.1) then Γ.pointAt ε (Lev.getD x.1.2 0) x.1.1
  else Γ.pointAt ε (Lev.getD (x.1.2 + 1) 0) x.1.1

/-- The end of a piece. -/
noncomputable def pieceFinish {Lev : List ℝ} (x : Γ.CutPiece ε Lev) : ℝ × ℝ :=
  if level ε (Γ.tail x.1.1) < level ε (Γ.head x.1.1) then Γ.pointAt ε (Lev.getD (x.1.2 + 1) 0) x.1.1
  else Γ.pointAt ε (Lev.getD x.1.2 0) x.1.1

variable {Γ ε} {Lev : List ℝ}

/-- The height of the point of a segment at a height. -/
@[simp]
theorem level_pointAt (c : ℝ) (e : Fin Γ.numEdges) : level ε (Γ.pointAt ε c e) = c := by
  simp [level, pointAt]

/-- An end is the point of its segment at its height. -/
theorem IsSweep.pointAt_end (h : Γ.IsSweep ε) {p : ℝ × ℝ} {e : Fin Γ.numEdges}
    (hp : Γ.tail e = p ∨ Γ.head e = p) : Γ.pointAt ε (level ε p) e = p := by
  refine Prod.ext (h.abscissa_end hp) ?_
  have hx := h.abscissa_end hp
  simp only [pointAt, hx]
  simp [level]

/-- The point at a height of a segment is on it. -/
theorem IsSweep.pointAt_mem (h : Γ.IsSweep ε) {c : ℝ} {e : Fin Γ.numEdges}
    (hc : Γ.InRange ε c e) : Γ.pointAt ε c e ∈ segment ℝ (Γ.tail e) (Γ.head e) :=
  h.mem_segment hc

/-- A point between two points of a segment is that at its height, between theirs. -/
theorem eq_pointAt_of_mem {a b : ℝ} {e : Fin Γ.numEdges} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (Γ.pointAt ε a e) (Γ.pointAt ε b e)) :
    level ε z ∈ Set.uIcc a b ∧ z = Γ.pointAt ε (level ε z) e := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hlev : level ε (Γ.pointAt ε a e + t • (Γ.pointAt ε b e - Γ.pointAt ε a e)) =
      a + t * (b - a) := by
    simp [level, pointAt]
    ring
  have hx : Γ.abscissa ε (a + t * (b - a)) e =
      Γ.abscissa ε a e + t * (Γ.abscissa ε b e - Γ.abscissa ε a e) := by
    rw [abscissa_eq_add a (a + t * (b - a)), abscissa_eq_add a b]
    ring
  rw [hlev]
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · rcases le_total a b with hab | hab
    · exact Set.mem_uIcc_of_le (by nlinarith [ht.1]) (by nlinarith [ht.2])
    · exact Set.mem_uIcc_of_ge (by nlinarith [ht.2]) (by nlinarith [ht.1])
  · simp [pointAt, hx]
  · simp [pointAt, hx]
    ring

/-- A point of a segment is that at its height. -/
theorem IsSweep.eq_pointAt (h : Γ.IsSweep ε) {e : Fin Γ.numEdges} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (Γ.tail e) (Γ.head e)) :
    Γ.InRange ε (level ε z) e ∧ z = Γ.pointAt ε (level ε z) e := by
  have ht := h.pointAt_end (e := e) (Or.inl rfl)
  have hh := h.pointAt_end (e := e) (Or.inr rfl)
  rw [← ht, ← hh] at hz
  exact eq_pointAt_of_mem hz

/-- A piece is not a point. -/
theorem IsCutting.level_lt (hL : Γ.IsCutting ε Lev) {i j : ℕ} (hij : i < j) (hj : j < Lev.length) :
    Lev.getD i 0 < Lev.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (hij.trans hj), List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.1 hL.sorted i j (hij.trans hj) hj hij

/-- The position of a level is determined by it. -/
theorem IsCutting.index_eq (hL : Γ.IsCutting ε Lev) {i j : ℕ} (hi : i < Lev.length)
    (hj : j < Lev.length) (h : Lev.getD i 0 = Lev.getD j 0) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (hL.level_lt hij hj).ne
  · exact hij
  · exact absurd h (hL.level_lt hij hi).ne'

/-- A level has a position. -/
theorem exists_index_of_mem {c : ℝ} (hc : c ∈ Lev) : ∃ i < Lev.length, Lev.getD i 0 = c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

/-- Both ends of a piece are on its segment, and the piece runs along it. -/
theorem pieceStart_ne_pieceFinish (hL : Γ.IsCutting ε Lev) (x : Γ.CutPiece ε Lev) :
    Γ.pieceStart ε x ≠ Γ.pieceFinish ε x := by
  intro hx
  have hlt := hL.level_lt (Nat.lt_succ_self x.1.2) (by omega)
  have h' := congrArg (level ε) hx
  unfold pieceStart pieceFinish at h'
  split_ifs at h' <;> simp only [level_pointAt] at h' <;> linarith

/-- The ends of a piece as a set. -/
theorem piece_ends (x : Γ.CutPiece ε Lev) :
    ({Γ.pieceStart ε x, Γ.pieceFinish ε x} : Set (ℝ × ℝ)) =
      {Γ.pointAt ε (Lev.getD x.1.2 0) x.1.1, Γ.pointAt ε (Lev.getD (x.1.2 + 1) 0) x.1.1} := by
  unfold pieceStart pieceFinish
  split_ifs
  · rfl
  · exact Set.pair_comm _ _

/-- The segment of a piece. -/
theorem piece_segment (x : Γ.CutPiece ε Lev) :
    segment ℝ (Γ.pieceStart ε x) (Γ.pieceFinish ε x) =
      segment ℝ (Γ.pointAt ε (Lev.getD x.1.2 0) x.1.1)
        (Γ.pointAt ε (Lev.getD (x.1.2 + 1) 0) x.1.1) := by
  unfold pieceStart pieceFinish
  split_ifs
  · rfl
  · exact segment_symm ℝ _ _

/-- A level between two consecutive ones is one of them. -/
theorem IsCutting.eq_of_mem_Icc (hL : Γ.IsCutting ε Lev) {i : ℕ} (hi : i + 1 < Lev.length)
    {c : ℝ} (hc : c ∈ Lev) (h : c ∈ Set.uIcc (Lev.getD i 0) (Lev.getD (i + 1) 0)) :
    c = Lev.getD i 0 ∨ c = Lev.getD (i + 1) 0 := by
  obtain ⟨j, hj, rfl⟩ := exists_index_of_mem hc
  rw [Set.uIcc_of_le (hL.level_lt (Nat.lt_succ_self i) hi).le] at h
  rcases lt_trichotomy j i with hji | rfl | hji
  · exact absurd h.1 (not_le.2 (hL.level_lt hji (by omega)))
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hji) with rfl | hji'
    · exact Or.inr rfl
    · exact absurd h.2 (not_le.2 (hL.level_lt hji' hj))

/-- Two pieces meet only in common ends. -/
theorem piece_meet' (h : Γ.IsSweep ε) (hL : Γ.IsCutting ε Lev) {x y : Γ.CutPiece ε Lev}
    (hxy : x ≠ y) :
    segment ℝ (Γ.pieceStart ε x) (Γ.pieceFinish ε x) ∩
        segment ℝ (Γ.pieceStart ε y) (Γ.pieceFinish ε y) ⊆
      ({Γ.pieceStart ε x, Γ.pieceFinish ε x} : Set (ℝ × ℝ)) ∩
        {Γ.pieceStart ε y, Γ.pieceFinish ε y} := by
  rw [piece_segment, piece_segment, piece_ends, piece_ends]
  rintro z ⟨hz, hz'⟩
  obtain ⟨hc, hzx⟩ := eq_pointAt_of_mem hz
  obtain ⟨hc', hzy⟩ := eq_pointAt_of_mem hz'
  obtain ⟨⟨e, i⟩, hi⟩ := x
  obtain ⟨⟨e', i'⟩, hi'⟩ := y
  have hi1 : (i : ℕ) + 1 < Lev.length := by omega
  have hi1' : (i' : ℕ) + 1 < Lev.length := by omega
  suffices hlev : (level ε z = Lev.getD i 0 ∨ level ε z = Lev.getD (i + 1) 0) ∧
      (level ε z = Lev.getD i' 0 ∨ level ε z = Lev.getD (i' + 1) 0) by
    obtain ⟨h1, h2⟩ := hlev
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1 <;> rw [h1] at hzx
      exacts [Or.inl hzx, Or.inr hzx]
    · rcases h2 with h2 | h2 <;> rw [h2] at hzy
      exacts [Or.inl hzy, Or.inr hzy]
  by_cases hee : e = e'
  · subst hee
    simp only at hc hc'
    rw [Set.uIcc_of_le (hL.level_lt (Nat.lt_succ_self _) hi1).le] at hc
    rw [Set.uIcc_of_le (hL.level_lt (Nat.lt_succ_self _) hi1').le] at hc'
    have hne : (i : ℕ) ≠ i' := fun hii => hxy (by
      obtain rfl := Fin.ext hii
      rfl)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with he | he
      · rw [← he] at hc' ⊢
        exact ⟨Or.inr (le_antisymm hc.2 hc'.1), Or.inl (le_antisymm hc.2 hc'.1)⟩
      · linarith [hc.2, hc'.1, hL.level_lt he (by omega)]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with he | he
      · rw [← he] at hc ⊢
        exact ⟨Or.inl (le_antisymm hc'.2 hc.1), Or.inr (le_antisymm hc'.2 hc.1)⟩
      · linarith [hc'.2, hc.1, hL.level_lt he (by omega)]
  · have hs : z ∈ segment ℝ (Γ.tail e) (Γ.head e) :=
      (convex_segment _ _).segment_subset (h.pointAt_mem hi.1) (h.pointAt_mem hi.2) hz
    have hs' : z ∈ segment ℝ (Γ.tail e') (Γ.head e') :=
      (convex_segment _ _).segment_subset (h.pointAt_mem hi'.1) (h.pointAt_mem hi'.2) hz'
    have hend := (Γ.meet e e' hee ⟨hs, hs'⟩).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hend
    have hmem : level ε z ∈ Lev := hL.cover z (by
      rcases hend with rfl | rfl
      exacts [tail_mem_points e, head_mem_points e])
    exact ⟨hL.eq_of_mem_Icc hi1 hmem hc, hL.eq_of_mem_Icc hi1' hmem hc'⟩

open Classical in
/-- The number of pieces of a segment that start, or that finish, at a point: one exactly if it is
a level point of the segment other than its head, or than its tail. -/
theorem card_piece_ends (h : Γ.IsSweep ε) (hL : Γ.IsCutting ε Lev) (e : Fin Γ.numEdges)
    (q : ℝ × ℝ) :
    (∑ x : Γ.CutPiece ε Lev, if x.1.1 = e ∧ Γ.pieceStart ε x = q then 1 else 0) =
        (if q ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ level ε q ∈ Lev ∧ q ≠ Γ.head e then 1 else 0) ∧
      (∑ x : Γ.CutPiece ε Lev, if x.1.1 = e ∧ Γ.pieceFinish ε x = q then 1 else 0) =
        if q ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ level ε q ∈ Lev ∧ q ≠ Γ.tail e then 1 else 0 := by
  -- the pieces with lower or upper end at the point
  have main : ∀ up : Bool,
      (∑ x : Γ.CutPiece ε Lev, if x.1.1 = e ∧
        Γ.pointAt ε (Lev.getD (x.1.2 + cond up 1 0) 0) x.1.1 = q then 1 else 0) =
      if q ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ level ε q ∈ Lev ∧
        level ε q ≠ cond up (min (level ε (Γ.tail e)) (level ε (Γ.head e)))
          (max (level ε (Γ.tail e)) (level ε (Γ.head e))) then 1 else 0 := by
    intro up
    split_ifs with hq
    · obtain ⟨hs, hmem, hne⟩ := hq
      obtain ⟨hr, hqp⟩ := h.eq_pointAt hs
      obtain ⟨j, hj, hjq⟩ := exists_index_of_mem hmem
      obtain ⟨a, ha, hat⟩ := exists_index_of_mem (hL.cover _ (tail_mem_points e))
      obtain ⟨b, hb, hbh⟩ := exists_index_of_mem (hL.cover _ (head_mem_points e))
      have mono : ∀ {u v : ℕ}, u < Lev.length → v < Lev.length →
          Lev.getD u 0 ≤ Lev.getD v 0 → u ≤ v := fun {u v} hu hv hle =>
        le_of_not_gt fun hlt => (hL.level_lt hlt hu).not_ge hle
      have mono' : ∀ {u v : ℕ}, v < Lev.length → u ≤ v → Lev.getD u 0 ≤ Lev.getD v 0 :=
        fun {u v} hv huv => by
          rcases eq_or_lt_of_le huv with rfl | hlt
          exacts [le_rfl, (hL.level_lt hlt hv).le]
      rw [← hat, ← hbh, ← hjq] at hne
      rw [InRange, ← hat, ← hbh, ← hjq, Set.mem_uIcc] at hr
      obtain ⟨i, hi, hij, hi1, hi2⟩ : ∃ i, i + 1 < Lev.length ∧ i + cond up 1 0 = j ∧
          Γ.InRange ε (Lev.getD i 0) e ∧ Γ.InRange ε (Lev.getD (i + 1) 0) e := by
        have hrange : ∀ u, (a ≤ u ∧ u ≤ b ∨ b ≤ u ∧ u ≤ a) → Γ.InRange ε (Lev.getD u 0) e := by
          intro u hu
          rw [InRange, ← hat, ← hbh]
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Set.mem_uIcc_of_le (mono' (h2.trans_lt hb) h1) (mono' hb h2)
          · exact Set.mem_uIcc_of_ge (mono' (h2.trans_lt ha) h1) (mono' ha h2)
        have hjab : a ≤ j ∧ j ≤ b ∨ b ≤ j ∧ j ≤ a := hr.imp
          (fun h' => ⟨mono ha hj h'.1, mono hj hb h'.2⟩)
          (fun h' => ⟨mono hb hj h'.1, mono hj ha h'.2⟩)
        have hjne : j ≠ cond up (min a b) (max a b) := by
          intro hc
          refine hne ?_
          rcases le_total a b with hab | hab
          · rw [min_eq_left (mono' hb hab), max_eq_right (mono' hb hab), hc]
            cases up <;> simp [hab]
          · rw [min_eq_right (mono' ha hab), max_eq_left (mono' ha hab), hc]
            cases up <;> simp [hab]
        cases up
        · simp only [cond_false] at hjne ⊢
          exact ⟨j, by omega, rfl, hrange j hjab, hrange (j + 1) (by omega)⟩
        · simp only [cond_true] at hjne ⊢
          exact ⟨j - 1, by omega, by omega, hrange (j - 1) (by omega),
            hrange (j - 1 + 1) (by omega)⟩
      rw [Finset.sum_eq_single (⟨(e, ⟨i, by omega⟩), hi1, hi2⟩ : Γ.CutPiece ε Lev)]
      · rw [if_pos ⟨rfl, by simp only [hij, hjq]; exact hqp.symm⟩]
      · rintro ⟨⟨e', i'⟩, _⟩ - hne'
        refine if_neg fun hh => hne' ?_
        obtain ⟨rfl, hpt⟩ := hh
        have := congrArg (level ε) hpt
        rw [level_pointAt, ← hjq] at this
        have := hL.index_eq (by cases up <;> simp <;> omega) hj this
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only at this ⊢; omega)))
      · simp
    · refine Finset.sum_eq_zero fun x _ => if_neg fun hh => hq ?_
      obtain ⟨rfl, rfl⟩ := hh
      have hi : (x.1.2 : ℕ) + cond up 1 0 < Lev.length := by cases up <;> simp <;> omega
      refine ⟨h.pointAt_mem (by cases up; exacts [x.2.1, x.2.2]), ?_, ?_⟩
      · rw [level_pointAt, List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      · rw [level_pointAt]
        have hlt := hL.level_lt (Nat.lt_succ_self (x.1.2 : ℕ)) (by omega)
        have h1 := x.2.1
        have h2 := x.2.2
        simp only [InRange] at h1 h2
        cases up
        · intro heq
          simp only [cond_false, add_zero] at heq
          exact (hlt.trans_le h2.2).ne heq
        · intro heq
          simp only [cond_true] at heq
          exact (h1.1.trans_lt hlt).ne' heq
  have hends : ∀ p, (Γ.tail e = p ∨ Γ.head e = p) → q ∈ segment ℝ (Γ.tail e) (Γ.head e) →
      (level ε q = level ε p ↔ q = p) := fun p hp hs =>
    ⟨fun he => by rw [(h.eq_pointAt hs).2, he, h.pointAt_end hp], fun he => by rw [he]⟩
  have m0 := main false
  have m1 := main true
  simp only [cond_false, cond_true, add_zero] at m0 m1
  rcases lt_or_gt_of_ne (h.level_ne e) with hlt | hlt
  · rw [min_eq_left hlt.le] at m1
    rw [max_eq_right hlt.le] at m0
    constructor
    · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (m0.trans ?_)
      · congr 1
        exact propext (and_congr_right fun hx => by
          rw [pieceStart, if_pos (by rw [hx]; exact hlt)])
      · congr 1
        exact propext (and_congr_right fun hs => and_congr_right fun _ =>
          not_congr (hends _ (Or.inr rfl) hs))
    · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (m1.trans ?_)
      · congr 1
        exact propext (and_congr_right fun hx => by
          rw [pieceFinish, if_pos (by rw [hx]; exact hlt)])
      · congr 1
        exact propext (and_congr_right fun hs => and_congr_right fun _ =>
          not_congr (hends _ (Or.inl rfl) hs))
  · rw [min_eq_right hlt.le] at m1
    rw [max_eq_left hlt.le] at m0
    constructor
    · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (m1.trans ?_)
      · congr 1
        exact propext (and_congr_right fun hx => by
          rw [pieceStart, if_neg (by rw [hx]; exact hlt.not_gt)])
      · congr 1
        exact propext (and_congr_right fun hs => and_congr_right fun _ =>
          not_congr (hends _ (Or.inr rfl) hs))
    · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (m0.trans ?_)
      · congr 1
        exact propext (and_congr_right fun hx => by
          rw [pieceFinish, if_neg (by rw [hx]; exact hlt.not_gt)])
      · congr 1
        exact propext (and_congr_right fun hs => and_congr_right fun _ =>
          not_congr (hends _ (Or.inl rfl) hs))

open Classical in
/-- A weighted number of pieces at a point, segment by segment. -/
theorem sum_pieces (g : Fin Γ.numEdges → ℕ) (f : Γ.CutPiece ε Lev → ℝ × ℝ) (q : ℝ × ℝ) :
    (∑ x, if f x = q then g x.1.1 else 0) =
      ∑ e, g e * ∑ x, if x.1.1 = e ∧ f x = q then 1 else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x.1.1]
  · split_ifs with hf hg <;> simp_all
  · intro e _ he
    rw [if_neg fun hh => he hh.1.symm, mul_zero]
  · simp

variable (Γ ε Lev)

open Classical in
/-- The number of the pieces. -/
noncomputable def cutSize : ℕ := Fintype.card (Γ.CutPiece ε Lev)

open Classical in
/-- The piece with a given number. -/
noncomputable def cutPiece : Fin (Γ.cutSize ε Lev) ≃ Γ.CutPiece ε Lev :=
  (Fintype.equivFin _).symm

open Classical in
/-- The web cut at levels. -/
noncomputable def cut (h : Γ.IsSweep ε) (hL : Γ.IsCutting ε Lev) : PlaneWeb where
  numEdges := Γ.cutSize ε Lev
  tail x := Γ.pieceStart ε (Γ.cutPiece ε Lev x)
  head x := Γ.pieceFinish ε (Γ.cutPiece ε Lev x)
  thickness x := Γ.thickness (Γ.cutPiece ε Lev x).1.1
  thickness_pos x := Γ.thickness_pos _
  tail_ne_head x := pieceStart_ne_pieceFinish hL _
  meet x y hxy := piece_meet' h hL ((Γ.cutPiece ε Lev).injective.ne hxy)
  flow q := by
    simp only [Finset.sum_filter]
    rw [(Γ.cutPiece ε Lev).sum_comp fun x =>
        if Γ.pieceFinish ε x = q then Γ.thickness x.1.1 else 0,
      (Γ.cutPiece ε Lev).sum_comp fun x =>
        if Γ.pieceStart ε x = q then Γ.thickness x.1.1 else 0,
      sum_pieces, sum_pieces]
    simp_rw [(card_piece_ends h hL _ q).1, (card_piece_ends h hL _ q).2]
    have hflow := Γ.flow q
    simp only [Finset.sum_filter] at hflow
    rw [← add_right_cancel_iff (a := ∑ e, if Γ.tail e = q then Γ.thickness e else 0),
      ← Finset.sum_add_distrib]
    conv_rhs => rw [← hflow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases ht : Γ.tail e = q
    · subst ht
      simp [left_mem_segment, hL.cover _ (tail_mem_points e), Γ.tail_ne_head e,
        Ne.symm (Γ.tail_ne_head e)]
    by_cases hh : Γ.head e = q
    · subst hh
      simp [right_mem_segment, hL.cover _ (head_mem_points e), Γ.tail_ne_head e,
        Ne.symm (Γ.tail_ne_head e)]
    simp [ht, hh, Ne.symm ht, Ne.symm hh]
  degree q hq := by
    obtain ⟨e₀, hs₀, hmem⟩ : ∃ e, q ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ level ε q ∈ Lev := by
      have key : ∀ (x : Γ.CutPiece ε Lev) (i : ℕ), i < Lev.length →
          Γ.InRange ε (Lev.getD i 0) x.1.1 →
          ∃ e, Γ.pointAt ε (Lev.getD i 0) x.1.1 ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧
            level ε (Γ.pointAt ε (Lev.getD i 0) x.1.1) ∈ Lev := fun x i hi hr =>
        ⟨_, h.pointAt_mem hr, by
          rw [level_pointAt, List.getD_eq_getElem _ _ hi]
          exact List.getElem_mem hi⟩
      rcases hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
      all_goals
        simp only [pieceStart, pieceFinish]
        split_ifs
      exacts [key _ _ (by omega) (Γ.cutPiece ε Lev x).2.1,
        key _ _ (by omega) (Γ.cutPiece ε Lev x).2.2,
        key _ _ (by omega) (Γ.cutPiece ε Lev x).2.2,
        key _ _ (by omega) (Γ.cutPiece ε Lev x).2.1]
    have hcount : (Finset.univ.filter fun x : Fin (Γ.cutSize ε Lev) =>
        Γ.pieceStart ε (Γ.cutPiece ε Lev x) = q ∨
          Γ.pieceFinish ε (Γ.cutPiece ε Lev x) = q).card =
        ∑ e, ((if q ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ q ≠ Γ.head e then 1 else 0) +
          if q ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧ q ≠ Γ.tail e then 1 else 0) := by
      rw [Finset.card_filter, (Γ.cutPiece ε Lev).sum_comp fun x =>
          if Γ.pieceStart ε x = q ∨ Γ.pieceFinish ε x = q then 1 else 0]
      have hsplit : ∀ x : Γ.CutPiece ε Lev,
          (if Γ.pieceStart ε x = q ∨ Γ.pieceFinish ε x = q then 1 else 0 : ℕ) =
            (if Γ.pieceStart ε x = q then (fun _ => 1) x.1.1 else 0) +
              if Γ.pieceFinish ε x = q then (fun _ => 1) x.1.1 else 0 := fun x => by
        have := pieceStart_ne_pieceFinish hL x
        split_ifs <;> simp_all
      rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib,
        sum_pieces (fun _ => 1), sum_pieces (fun _ => 1), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [(card_piece_ends h hL e q).1, (card_piece_ends h hL e q).2]
      simp [hmem]
    show Finset.card _ ∈ _
    rw [hcount]
    by_cases hp : ∃ e, Γ.tail e = q ∨ Γ.head e = q
    · obtain ⟨e₁, he₁⟩ := hp
      have hdeg := Γ.degree q (by rcases he₁ with he₁ | he₁ <;> simp [← he₁])
      rw [Finset.card_filter] at hdeg
      convert hdeg using 1
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hee : Γ.tail e = q ∨ Γ.head e = q
      · rcases hee with rfl | rfl <;>
          simp [left_mem_segment, right_mem_segment, Γ.tail_ne_head e, Ne.symm (Γ.tail_ne_head e)]
      · have hns : q ∉ segment ℝ (Γ.tail e) (Γ.head e) := fun hs => by
          have hne : e ≠ e₁ := fun he => hee (he ▸ he₁)
          have := (Γ.meet e e₁ hne ⟨hs, by
            rcases he₁ with rfl | rfl
            exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]⟩).1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          exact hee (this.imp Eq.symm Eq.symm)
        simp [hns, hee]
    · simp only [not_exists, not_or] at hp
      rw [Finset.sum_eq_single e₀]
      · simp [hs₀, Ne.symm (hp e₀).1, Ne.symm (hp e₀).2]
      · intro e _ hne
        have hns : q ∉ segment ℝ (Γ.tail e) (Γ.head e) := fun hs => by
          have := (Γ.meet e e₀ hne ⟨hs, hs₀⟩).1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          rcases this with rfl | rfl
          exacts [(hp e).1 rfl, (hp e).2 rfl]
        simp [hns]
      · simp

variable {Γ ε Lev}

open Classical in
/-- The web cut at levels is a subdivision. -/
theorem isSubdivision_cut (h : Γ.IsSweep ε) (hL : Γ.IsCutting ε Lev) :
    IsSubdivision Γ (Γ.cut ε Lev h hL) fun x => (Γ.cutPiece ε Lev x).1.1 := by
  have hmem : ∀ x : Γ.CutPiece ε Lev,
      Γ.pieceStart ε x ∈ segment ℝ (Γ.tail x.1.1) (Γ.head x.1.1) ∧
        Γ.pieceFinish ε x ∈ segment ℝ (Γ.tail x.1.1) (Γ.head x.1.1) := fun x => by
    have h1 := h.pointAt_mem x.2.1
    have h2 := h.pointAt_mem x.2.2
    unfold pieceStart pieceFinish
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hfirst : ∀ e, ∃ x : Γ.CutPiece ε Lev, x.1.1 = e ∧ Γ.pieceStart ε x = Γ.tail e := by
    intro e
    by_contra hc
    have := (card_piece_ends h hL e (Γ.tail e)).1
    rw [Finset.sum_eq_zero fun x _ => if_neg fun hx => hc ⟨x, hx⟩,
      if_pos ⟨left_mem_segment ℝ _ _, hL.cover _ (tail_mem_points e), Γ.tail_ne_head e⟩] at this
    exact zero_ne_one this
  have hlast : ∀ e, ∃ x : Γ.CutPiece ε Lev, x.1.1 = e ∧ Γ.pieceFinish ε x = Γ.head e := by
    intro e
    by_contra hc
    have := (card_piece_ends h hL e (Γ.head e)).2
    rw [Finset.sum_eq_zero fun x _ => if_neg fun hx => hc ⟨x, hx⟩,
      if_pos ⟨right_mem_segment ℝ _ _, hL.cover _ (head_mem_points e),
        (Γ.tail_ne_head e).symm⟩] at this
    exact zero_ne_one this
  refine ⟨fun x => (hmem _).1, fun x => (hmem _).2, fun x => ?_, fun _ => rfl, fun e => ?_,
    fun e => ?_⟩
  · show ∃ t : ℝ, 0 < t ∧ Γ.pieceFinish ε (Γ.cutPiece ε Lev x) -
      Γ.pieceStart ε (Γ.cutPiece ε Lev x) = _
    generalize Γ.cutPiece ε Lev x = x
    have hlt := hL.level_lt (Nat.lt_succ_self (x.1.2 : ℕ)) (by omega)
    have hd := sub_ne_zero.2 (h.level_ne x.1.1).symm
    set d := level ε (Γ.head x.1.1) - level ε (Γ.tail x.1.1) with hdd
    have key : ∀ a b : ℝ, Γ.pointAt ε b x.1.1 - Γ.pointAt ε a x.1.1 =
        ((b - a) / d) • (Γ.head x.1.1 - Γ.tail x.1.1) := by
      intro a b
      ext
      · simp only [pointAt, abscissa, slope, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, ← hdd]
        field_simp
        ring
      · simp only [pointAt, abscissa, slope, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, ← hdd]
        field_simp
        simp only [hdd, level]
        ring
    unfold pieceStart pieceFinish
    split_ifs with hup
    · exact ⟨_, div_pos (by linarith) (sub_pos.2 hup), key _ _⟩
    · refine ⟨_, div_pos_of_neg_of_neg (by linarith) ?_, key _ _⟩
      exact lt_of_le_of_ne (sub_nonpos.2 (not_lt.1 hup)) hd
  · obtain ⟨x, hx, hs⟩ := hfirst e
    exact ⟨(Γ.cutPiece ε Lev).symm x, by simp [hx], by
      show Γ.pieceStart ε (Γ.cutPiece ε Lev ((Γ.cutPiece ε Lev).symm x)) = _
      rw [Equiv.apply_symm_apply, hs]⟩
  · obtain ⟨x, hx, hs⟩ := hlast e
    exact ⟨(Γ.cutPiece ε Lev).symm x, by simp [hx], by
      show Γ.pieceFinish ε (Γ.cutPiece ε Lev ((Γ.cutPiece ε Lev).symm x)) = _
      rw [Equiv.apply_symm_apply, hs]⟩

end PlaneWeb

end GlFoam
