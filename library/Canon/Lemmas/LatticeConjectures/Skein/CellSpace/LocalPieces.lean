import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Flags
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutEuler
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutFaces

/-!
# Flags and the pieces of the cut surface at a vertex

The boundary of the thickened vertex cut along the curves falls into pieces: the regions of its
two hexagons, joined across the gaps of the corners. A flag lies next to one of them, and the
changes of its edge and of its two-cell keep it. A count of regions bounds the number of these
pieces from below.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.flagSign`: the sign that every change of a flag changes.
* `LatticeConjectures.PlaquetteCurves.vertexPieceSetoid`: gaps in one piece at a vertex.
* `LatticeConjectures.PlaquetteCurves.flagPiece`: the piece next to a flag.

## Main results

* `LatticeConjectures.PlaquetteCurves.flagPiece_surjective`: every piece is next to a flag.
* `LatticeConjectures.PlaquetteCurves.card_flag_le_vertexPiece`: four times the pieces and four
  times the vertices are at least the flags.
-/

namespace LatticeConjectures

open CombinatorialMapB Function

/-- Each further identification loses at most one class. -/
theorem exists_identify {α : Type*} [Finite α] (pairs : List (α × α)) :
    ∃ f : α → α, (∀ p ∈ pairs, f p.1 = f p.2) ∧
      Nat.card α ≤ (Set.range f).ncard + pairs.length := by
  classical
  induction pairs with
  | nil => exact ⟨id, by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨f, hf, hcard⟩ := ih
    let m : α → α := fun u => if u = f p.2 then f p.1 else u
    refine ⟨m ∘ f, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · simp only [comp_apply, m, if_true]
        by_cases e : f q.1 = f q.2 <;> simp [e]
      · exact congrArg m (hf q hq)
    · have hsub : Set.range f \ {f p.2} ⊆ Set.range (m ∘ f) := by
        rintro _ ⟨⟨a, rfl⟩, ha⟩
        exact ⟨a, if_neg ha⟩
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 : (Set.range f).ncard ≤ (Set.range f \ {f p.2}).ncard + 1 :=
        Set.ncard_le_ncard_sdiff_add_ncard (Set.range f) {f p.2} |>.trans (by simp)
      rw [List.length_cons]
      omega

namespace PlaquetteCurves

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The sign of a flag: its side in the upper sheet, the other one in the lower. -/
def flagSign (f : L.Flag) : Bool :=
  xor f.2 f.1.1.2.2.1

/-- Every change of a flag changes its sign. -/
theorem flagSign_change (k : Fin 4) (f : L.Flag) :
    L.flagSign (L.change k f) = !L.flagSign f := by
  fin_cases k
  · obtain ⟨⟨⟨d, c, t, i⟩, rfl : c = false⟩, s⟩ := f
    cases t <;> cases s <;> rfl
  · obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
    change L.flagSign (L.otherEdge f) = _
    rw [L.otherEdge_eq f hk hend]
    have hsheet : ∀ j, j ≤ k → (L.next^[j] f.1.1).2.2.1 = not^[j] f.1.1.2.2.1 := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        have hc := hk j (by omega)
        rw [iterate_succ_apply'] at hc ⊢
        rw [iterate_succ_apply', ← ih (by omega)]
        have hc' : (L.chord (L.next^[j] f.1.1)).2.1 = true := by
          rwa [PlaquetteCurves.next, joinPoint_side] at hc
        rw [← L.chord_sheet (L.next^[j] f.1.1)]
        revert hc'
        unfold PlaquetteCurves.next
        generalize L.chord _ = y
        intro hc'
        obtain ⟨d, c, t, i⟩ := y
        obtain rfl : c = true := hc'
        rfl
    simp only [flagSign, L.chord_sheet, hsheet k le_rfl, iterate_succ_apply']
    have : ∀ (n : ℕ) (a b : Bool), xor (not (not^[n] a)) (not^[n] b) = !xor a b := by
      intro n
      induction n with
      | zero => intro a b; cases a <;> cases b <;> rfl
      | succ n ih =>
        intro a b
        rw [iterate_succ_apply, iterate_succ_apply, ih]
        cases a <;> cases b <;> rfl
    exact this k f.2 f.1.1.2.2.1
  · obtain ⟨⟨⟨d, c, t, i⟩, rfl : c = false⟩, s⟩ := f
    change L.flagSign (L.otherCell _) = _
    have key : ∀ g : L.Flag, (g.2 = !s ∧ g.1.1.2.2.1 = t) ∨ (g.2 = s ∧ g.1.1.2.2.1 = !t) →
        L.flagSign g = !L.flagSign (⟨⟨d, false, t, i⟩, rfl⟩, s) := by
      rintro g (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only [flagSign, h1, h2] <;> cases t <;> cases s <;>
        rfl
    refine key _ ?_
    cases s
    · simp only [otherCell]
      by_cases h : 0 < (i : ℕ)
      · rw [if_pos h]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [if_neg h]
        by_cases h' : 0 < L.mid (Γ.edge d) (!t)
        · rw [dif_pos h']
          exact Or.inr ⟨rfl, rfl⟩
        · rw [dif_neg h']
          exact Or.inl ⟨rfl, rfl⟩
    · simp only [otherCell]
      by_cases h : (i : ℕ) + 1 < L.mid (Γ.edge d) t
      · rw [dif_pos h]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [dif_neg h]
        by_cases h' : 0 < L.mid (Γ.edge d) (!t)
        · rw [dif_pos h']
          exact Or.inr ⟨rfl, rfl⟩
        · rw [dif_neg h']
          exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨⟨⟨d, c, t, i⟩, rfl : c = false⟩, s⟩ := f
    cases t <;> cases s <;> rfl

/-- Two gaps are in one piece at a vertex: regions of the hexagons are joined across the gaps
of corners. -/
def vertexPieceSetoid : Setoid L.Gap :=
  Relation.EqvGen.setoid fun a b =>
    (cutTurn L).SameCycle a b ∨ (a.2.1 = true ∧ b = L.joinGap a)

/-- The piece at a vertex of a gap. -/
abbrev vertexPiece (g : L.Gap) : Quotient L.vertexPieceSetoid :=
  Quotient.mk _ g

/-- The gap next to a point on one of its sides. -/
def sidedGap (y : Γ.SidePoint L.mid L.corner × Bool) : L.Gap :=
  if y.2 then gapAfter L y.1 else gapBefore L y.1

/-- The piece at the vertex next to a flag. -/
def flagPiece (f : L.Flag) : Quotient L.vertexPieceSetoid :=
  L.vertexPiece (L.sidedGap (f.1.1, f.2))

/-- The next gap of a region is in the same piece. -/
theorem vertexPiece_gapNext (g : L.Gap) :
    L.vertexPiece (gapNext L g) = L.vertexPiece g :=
  (Quotient.sound (s := L.vertexPieceSetoid)
    (Relation.EqvGen.rel g (gapNext L g) (Or.inl (sameCycle_gapNext L g)))).symm

/-- Across the gap of a corner is the same piece. -/
theorem vertexPiece_joinGap (g : L.Gap) (hg : g.2.1 = true) :
    L.vertexPiece (L.joinGap g) = L.vertexPiece g :=
  (Quotient.sound (s := L.vertexPieceSetoid)
    (Relation.EqvGen.rel g (L.joinGap g) (Or.inr ⟨hg, rfl⟩))).symm

/-- The last gaps of the middle of an edge in the two sheets are in one piece. -/
theorem vertexPiece_last (d : D) (t : Bool) :
    L.vertexPiece ⟨d, false, !t, Fin.last _⟩ = L.vertexPiece ⟨d, false, t, Fin.last _⟩ := by
  have h : ∀ t, L.vertexPiece ⟨d, true, t, 0⟩ = L.vertexPiece ⟨d, false, t, Fin.last _⟩ :=
    fun t => by
      rw [← L.vertexPiece_gapNext ⟨d, false, t, Fin.last _⟩, gapNext_last]
      rfl
  rw [← h, ← h]
  exact L.vertexPiece_joinGap ⟨d, true, t, 0⟩ rfl

/-- The first gaps of the middle of an edge in the two sheets are in one piece. -/
theorem vertexPiece_zero (d : D) (t : Bool) :
    L.vertexPiece ⟨d, false, !t, 0⟩ = L.vertexPiece ⟨d, false, t, 0⟩ := by
  obtain ⟨d, rfl⟩ := Γ.rot.surjective d
  have h : ∀ t, L.vertexPiece ⟨Γ.rot d, false, t, 0⟩ =
      L.vertexPiece ⟨d, true, t, Fin.last _⟩ := fun t => by
    rw [← L.vertexPiece_gapNext ⟨d, true, t, Fin.last _⟩, gapNext_last]
    rfl
  rw [h, h]
  exact L.vertexPiece_joinGap ⟨d, true, t, Fin.last _⟩ rfl

/-- Along a chord the side changes places and the piece stays. -/
theorem vertexPiece_chord (y : Γ.SidePoint L.mid L.corner) (s : Bool) :
    L.vertexPiece (L.sidedGap (L.chord y, !s)) = L.vertexPiece (L.sidedGap (y, s)) := by
  cases s
  · simp only [sidedGap, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [← gapNext_gapBefore, vertexPiece_gapNext]
  · simp only [sidedGap, Bool.not_true, if_true, Bool.false_eq_true, if_false]
    have h := gapNext_gapBefore L (L.chord y)
    rw [L.chord_chord] at h
    rw [← h, vertexPiece_gapNext]

/-- Across a corner the piece stays. -/
theorem vertexPiece_joinPoint (y : Γ.SidePoint L.mid L.corner) (hy : y.2.1 = true) (s : Bool) :
    L.vertexPiece (L.sidedGap (joinPoint y, s)) = L.vertexPiece (L.sidedGap (y, s)) := by
  cases s
  · have h := joinGap_gapBefore L y
    rw [if_pos hy] at h
    simp only [sidedGap, Bool.false_eq_true, if_false]
    rw [← h, L.vertexPiece_joinGap _ hy]
  · have h := joinGap_gapAfter L y
    rw [if_pos hy] at h
    simp only [sidedGap, if_true]
    rw [← h, L.vertexPiece_joinGap _ hy]

/-- A step along a curve at a vertex keeps the piece. -/
theorem vertexPiece_cornerStep (y : Γ.SidePoint L.mid L.corner × Bool) :
    L.vertexPiece (L.sidedGap (L.cornerStep y)) = L.vertexPiece (L.sidedGap y) := by
  unfold cornerStep
  split_ifs with h
  · rw [L.vertexPiece_chord, L.vertexPiece_joinPoint y.1 h]
  · rfl

/-- The change of the edge keeps the piece. -/
theorem flagPiece_otherEdge (f : L.Flag) : L.flagPiece (L.otherEdge f) = L.flagPiece f := by
  have key : ∀ n, L.vertexPiece (L.sidedGap (L.cornerStep^[n] (L.chord f.1.1, !f.2))) =
      L.flagPiece f := fun n => by
    induction n with
    | zero => exact L.vertexPiece_chord f.1.1 f.2
    | succ n ih => rw [iterate_succ_apply', L.vertexPiece_cornerStep, ih]
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  have hk' := key k
  rw [L.iterate_cornerStep _ _ hk k le_rfl] at hk'
  rw [L.otherEdge_eq f hk hend]
  exact hk'

/-- The change of the two-cell keeps the piece. -/
theorem flagPiece_otherCell : ∀ f : L.Flag, L.flagPiece (L.otherCell f) = L.flagPiece f
  | (⟨⟨d, false, top, i⟩, _⟩, true) => by
    simp only [otherCell]
    split_ifs with h h'
    · exact congrArg L.vertexPiece (gap_ext L rfl rfl)
    · have hi : (i : ℕ) + 1 = L.mid (Γ.edge d) top := le_antisymm i.isLt (not_lt.1 h)
      calc L.vertexPiece (L.sidedGap (⟨d, false, !top, _⟩, true))
          = L.vertexPiece ⟨d, false, !top, Fin.last _⟩ :=
            congrArg L.vertexPiece (gap_ext L rfl (by simp; omega))
        _ = L.vertexPiece ⟨d, false, top, Fin.last _⟩ := L.vertexPiece_last d top
        _ = _ := congrArg L.vertexPiece (gap_ext L rfl (by simp [hi]))
    · have hi : (i : ℕ) + 1 = L.mid (Γ.edge d) top := le_antisymm i.isLt (not_lt.1 h)
      calc L.vertexPiece (L.sidedGap (⟨d, false, top, _⟩, false))
          = L.vertexPiece ⟨d, false, top, 0⟩ := congrArg L.vertexPiece (gap_ext L rfl rfl)
        _ = L.vertexPiece ⟨d, false, !top, 0⟩ := (L.vertexPiece_zero d top).symm
        _ = L.vertexPiece ⟨d, false, !top, Fin.last _⟩ :=
            congrArg L.vertexPiece (gap_ext L rfl (by simp; omega))
        _ = L.vertexPiece ⟨d, false, top, Fin.last _⟩ := L.vertexPiece_last d top
        _ = _ := congrArg L.vertexPiece (gap_ext L rfl (by simp [hi]))
  | (⟨⟨d, false, top, i⟩, _⟩, false) => by
    simp only [otherCell]
    split_ifs with h h'
    · exact congrArg L.vertexPiece (gap_ext L rfl (by simp; omega))
    · calc L.vertexPiece (L.sidedGap (⟨d, false, !top, _⟩, false))
          = L.vertexPiece ⟨d, false, !top, 0⟩ := congrArg L.vertexPiece (gap_ext L rfl rfl)
        _ = L.vertexPiece ⟨d, false, top, 0⟩ := L.vertexPiece_zero d top
        _ = _ := congrArg L.vertexPiece (gap_ext L rfl (by simp; omega))
    · have hi : (i : ℕ) < L.mid (Γ.edge d) top := i.isLt
      calc L.vertexPiece (L.sidedGap (⟨d, false, top, _⟩, true))
          = L.vertexPiece ⟨d, false, top, Fin.last _⟩ :=
            congrArg L.vertexPiece (gap_ext L rfl (by simp; omega))
        _ = L.vertexPiece ⟨d, false, !top, Fin.last _⟩ := (L.vertexPiece_last d top).symm
        _ = L.vertexPiece ⟨d, false, !top, 0⟩ :=
            congrArg L.vertexPiece (gap_ext L rfl (by simp; omega))
        _ = L.vertexPiece ⟨d, false, top, 0⟩ := L.vertexPiece_zero d top
        _ = _ := congrArg L.vertexPiece (gap_ext L rfl (by simp; omega))
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- Every curve comes from a point to the middle of an edge. -/
theorem exists_iterate_middle (x : Γ.SidePoint L.mid L.corner) :
    ∃ k, (L.next^[k + 1] x).2.1 = false := by
  have hper : ∀ y, y ∈ Function.periodicPts L.next := fun y =>
    L.isCurveFamily.next_injective.mem_periodicPts y
  obtain ⟨p, ⟨n, hn⟩, -⟩ := L.cover x
  have hp := minimalPeriod_pos_of_mem_periodicPts (hper (L.start p))
  have hmul : n ≤ n * minimalPeriod L.next (L.start p) := Nat.le_mul_of_pos_right n hp
  rcases hn with hn | hn
  · change L.next^[n] (L.start p) = x at hn
    refine ⟨n * minimalPeriod L.next (L.start p) + minimalPeriod L.next (L.start p) - n - 1, ?_⟩
    rw [show n * minimalPeriod L.next (L.start p) + minimalPeriod L.next (L.start p) - n - 1 + 1 =
        n * minimalPeriod L.next (L.start p) + minimalPeriod L.next (L.start p) - n by omega,
      ← hn, ← iterate_add_apply, Nat.sub_add_cancel (by omega),
      ((((isPeriodicPt_minimalPeriod L.next (L.start p)).const_mul n).add
        (isPeriodicPt_minimalPeriod L.next (L.start p)))).eq]
    exact L.start_mid p
  · change L.next^[n] (L.start p) = L.chord x at hn
    refine ⟨n, ?_⟩
    have h := L.iterate_next_chord (L.start p) n n le_rfl
    rw [Nat.sub_self, iterate_zero_apply, hn, L.chord_chord] at h
    rw [iterate_succ_apply', h, PlaquetteCurves.next, L.chord_chord, joinPoint_side]
    exact L.start_mid p

/-- Next to every point is the piece of a flag. -/
theorem exists_flagPiece_eq_sidedGap (k : ℕ) :
    ∀ (x : Γ.SidePoint L.mid L.corner) (s : Bool), (L.next^[k + 1] x).2.1 = false →
      ∃ f, L.flagPiece f = L.vertexPiece (L.sidedGap (x, s)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x s hk
    by_cases hc : (L.chord x).2.1 = false
    · exact ⟨(⟨L.chord x, hc⟩, !s), L.vertexPiece_chord x s⟩
    · rw [Bool.not_eq_false] at hc
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero ?_
        rintro rfl
        rw [Function.iterate_one, PlaquetteCurves.next, joinPoint_side, hc] at hk
        exact absurd hk (by simp)
      rw [iterate_succ_apply] at hk
      obtain ⟨f, hf⟩ := ih m (Nat.lt_succ_self m) (L.next x) (!s) hk
      refine ⟨f, hf.trans ?_⟩
      rw [PlaquetteCurves.next, L.vertexPiece_joinPoint _ hc, L.vertexPiece_chord]

/-- The flag piece of the gap on the middle of an edge after its last point. -/
theorem exists_flagPiece_eq_last {d : D} {t : Bool} (ht : L.mid (Γ.edge d) t ≠ 0) :
    ∃ f, L.flagPiece f = L.vertexPiece ⟨d, false, t, Fin.last _⟩ :=
  ⟨(⟨⟨d, false, t, ⟨L.mid (Γ.edge d) t - 1,
      Nat.sub_lt (Nat.pos_of_ne_zero ht) Nat.one_pos⟩⟩, rfl⟩, true),
    congrArg L.vertexPiece (gap_ext L rfl (by simp; omega))⟩

/-- Every piece at a vertex is next to a flag when every edge is on a two-cell. -/
theorem flagPiece_surjective (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) :
    Surjective L.flagPiece := by
  have hlast : ∀ d t, ∃ f, L.flagPiece f = L.vertexPiece ⟨d, false, t, Fin.last _⟩ := by
    intro d t
    obtain ⟨t', ht'⟩ := hmid (Γ.edge d)
    obtain ⟨f, hf⟩ := L.exists_flagPiece_eq_last ht'
    refine ⟨f, hf.trans ?_⟩
    rcases Bool.eq_or_eq_not t' t with rfl | rfl
    · rfl
    · exact L.vertexPiece_last d t
  intro q
  induction q using Quotient.inductionOn with
  | h g =>
    rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
    · obtain ⟨k, hk⟩ := L.exists_iterate_middle x
      exact L.exists_flagPiece_eq_sidedGap k x false hk
    · obtain ⟨d, c, t, i⟩ := g
      dsimp only at h
      rw [h]
      cases c
      · exact hlast d t
      · have e : L.vertexPiece ⟨d, true, t, Fin.last _⟩ =
            L.vertexPiece ⟨Γ.rot d, false, t, 0⟩ := by
          rw [← L.vertexPiece_gapNext ⟨d, true, t, Fin.last _⟩, gapNext_last]
          rfl
        change ∃ f, L.flagPiece f = L.vertexPiece _
        rw [e]
        obtain ⟨t', ht'⟩ := hmid (Γ.edge (Γ.rot d))
        refine ⟨(⟨⟨Γ.rot d, false, t', ⟨0, Nat.pos_of_ne_zero ht'⟩⟩, rfl⟩, false), ?_⟩
        refine (congrArg L.vertexPiece (gap_ext L rfl (by simp) :
          _ = (⟨Γ.rot d, false, t', 0⟩ : L.Gap))).trans ?_
        rcases Bool.eq_or_eq_not t' t with rfl | rfl
        · rfl
        · exact L.vertexPiece_zero _ t

/-- Four times the pieces at vertices and four times the vertices are at least the flags. -/
theorem card_flag_le_vertexPiece [Finite V] :
    Nat.card L.Flag ≤ 4 * Nat.card (Quotient L.vertexPieceSetoid) + 4 * Nat.card V := by
  classical
  have := Fintype.ofFinite V
  let base : V → Bool → L.Gap := fun v t => ⟨surjInv Γ.vert_surjective v, false, t, 0⟩
  have hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t :=
    fun v t => ⟨surjInv_eq Γ.vert_surjective v, rfl⟩
  let R := Quotient (Equiv.Perm.SameCycle.setoid (cutTurn L))
  let mk : L.Gap → R := Quotient.mk _
  have hR := Nat.card_le_card_of_injective
    (fun k => (Quotient.mk _ (regionGap L base k) : R)) (regionGap_injective L base hbase)
  have hinner := two_mul_card_innerEnd L base hbase
  let pairs : List (R × R) := (Finset.univ : Finset (Σ d : D, Fin (L.corner d + 1))).toList.map
    fun j => (mk ⟨j.1, true, true, j.2⟩, mk ⟨j.1, true, false, j.2⟩)
  obtain ⟨f, hf, hcard⟩ := exists_identify pairs
  have hlen : (Finset.univ : Finset (Σ d : D, Fin (L.corner d + 1))).toList.length =
      ∑ d, L.corner d + Nat.card D := by
    simp [Fintype.card_sigma, Finset.sum_add_distrib]
  simp only [pairs, List.length_map, hlen] at hcard
  have hle : L.vertexPieceSetoid ≤ Setoid.ker fun g => f (mk g) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rcases h with h | ⟨hc, rfl⟩
      · exact congrArg f (Quotient.sound h)
      · obtain ⟨d, c, t, i⟩ := a
        obtain rfl : c = true := hc
        have := hf (mk ⟨d, true, true, i⟩, mk ⟨d, true, false, i⟩)
          (List.mem_map.2 ⟨⟨d, i⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
        cases t
        · exact this.symm
        · exact this
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  have hrange : (Set.range f).ncard ≤ Nat.card (Quotient L.vertexPieceSetoid) := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_surjective
      (Quotient.lift (fun g => (⟨f (mk g), Set.mem_range_self _⟩ : Set.range f))
        fun a b h => Subtype.ext (hle h)) ?_
    rintro ⟨_, q, rfl⟩
    induction q using Quotient.inductionOn with
    | h g => exact ⟨Quotient.mk _ g, rfl⟩
  have hflag : Nat.card L.Flag =
      2 * Nat.card {x : Γ.SidePoint L.mid L.corner // x.2.1 = false} := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  have hcorner : Nat.card {x : Γ.SidePoint L.mid L.corner // ¬x.2.1 = false} =
      2 * ∑ d, L.corner d := by
    let e : (Σ d : D, Bool × Fin (L.corner d)) ≃
        {x : Γ.SidePoint L.mid L.corner // ¬x.2.1 = false} :=
      { toFun := fun z => ⟨⟨z.1, true, z.2.1, z.2.2⟩, Bool.noConfusion⟩
        invFun := fun
          | ⟨⟨d, true, t, i⟩, _⟩ => ⟨d, t, i⟩
          | ⟨⟨_, false, _, _⟩, h⟩ => absurd rfl h
        left_inv := fun _ => rfl
        right_inv := fun
          | ⟨⟨_, true, _, _⟩, _⟩ => rfl
          | ⟨⟨_, false, _, _⟩, h⟩ => absurd rfl h }
    rw [← Nat.card_congr e, Nat.card_sigma, Finset.mul_sum]
    simp
  have hsum := Nat.card_congr
    (Equiv.sumCompl fun x : Γ.SidePoint L.mid L.corner => x.2.1 = false)
  have hD := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  rw [Nat.card_sum] at hsum
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hR
  change _ ≤ Nat.card R at hR
  omega

end PlaquetteCurves

end LatticeConjectures
