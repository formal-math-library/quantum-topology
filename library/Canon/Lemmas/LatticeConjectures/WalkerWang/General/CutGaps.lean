/-
The surface cut along plaquette curves, as two permutations of the gaps.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.LocalPotential
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The cut surface of a family of plaquette curves

The boundary surface of the thickened graph, cut along the curves, is made of the regions into
which the chords divide the hexagons, glued along the gaps. Seen from above, the gap after a gap
round its region is the next one on the same side, across the chord at a point, or round the end
of a side. The bottom sheet is seen from inside, so as an oriented surface the cut surface has
the darts `L.Gap`, the involution `joinGap`, and the turn `cutTurn`, which goes to the previous
gap in the top sheet and to the next one in the bottom sheet.

The composite `cutTurn * joinGapPerm` goes along a side of a curve, as `chord ∘ joinPoint`, or in
four steps round the point where the middles of an edge in the two sheets meet two corners.

## Main definitions

* `LatticeConjectures.gapNext`, `LatticeConjectures.gapPrev`: the gaps next round a region.
* `LatticeConjectures.cutTurn`, `LatticeConjectures.joinGapPerm`: the two permutations.
* `LatticeConjectures.sideGap`, `LatticeConjectures.rimGap`: the darts of the two kinds of faces.
* `LatticeConjectures.gapEquiv`: every gap is of exactly one of the two kinds.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The first gap of the side that follows a side round its hexagon. -/
def firstOfNextSide (d : D) : Bool → Bool → L.Gap
  | false, t => ⟨d, true, t, 0⟩
  | true, t => ⟨Γ.rot d, false, t, 0⟩

/-- The last gap of the side that comes before a side round its hexagon. -/
def lastOfPrevSide (d : D) : Bool → Bool → L.Gap
  | false, t => ⟨Γ.rot.symm d, true, t, Fin.last _⟩
  | true, t => ⟨d, false, t, Fin.last _⟩

/-- The gap that follows a gap round its region, counterclockwise as seen from above. -/
def gapNext (g : L.Gap) : L.Gap :=
  if h : (g.2.2.2 : ℕ) < Γ.sidePoints L.mid L.corner g.1 g.2.1 g.2.2.1 then
    gapAfter L (L.chord ⟨g.1, g.2.1, g.2.2.1, ⟨g.2.2.2, h⟩⟩)
  else firstOfNextSide L g.1 g.2.1 g.2.2.1

/-- The gap that comes before a gap round its region, counterclockwise as seen from above. -/
def gapPrev (g : L.Gap) : L.Gap :=
  if h : 0 < (g.2.2.2 : ℕ) then
    gapBefore L (L.chord ⟨g.1, g.2.1, g.2.2.1, ⟨g.2.2.2 - 1, by have := g.2.2.2.isLt; omega⟩⟩)
  else lastOfPrevSide L g.1 g.2.1 g.2.2.1

/-- After the gap before a point comes the gap after the other end of its chord. -/
theorem gapNext_gapBefore (x : Γ.SidePoint L.mid L.corner) :
    gapNext L (gapBefore L x) = gapAfter L (L.chord x) := by
  obtain ⟨d, c, t, i⟩ := x
  simp [gapNext, gapBefore]

/-- After the last gap of a side comes the first gap of the next side. -/
theorem gapNext_last (d : D) (c t : Bool) :
    gapNext L ⟨d, c, t, Fin.last _⟩ = firstOfNextSide L d c t := by
  simp [gapNext]

/-- Before the gap after a point comes the gap before the other end of its chord. -/
theorem gapPrev_gapAfter (x : Γ.SidePoint L.mid L.corner) :
    gapPrev L (gapAfter L x) = gapBefore L (L.chord x) := by
  obtain ⟨d, c, t, i⟩ := x
  simp [gapPrev, gapAfter]

/-- Before the first gap of a side comes the last gap of the previous side. -/
theorem gapPrev_zero (d : D) (c t : Bool) :
    gapPrev L ⟨d, c, t, 0⟩ = lastOfPrevSide L d c t := by
  simp [gapPrev]

/-- A gap lies before a point or at the end of its side. -/
theorem eq_gapBefore_or_last (g : L.Gap) :
    (∃ x, gapBefore L x = g) ∨ g = ⟨g.1, g.2.1, g.2.2.1, Fin.last _⟩ := by
  obtain ⟨d, c, t, i⟩ := g
  induction i using Fin.lastCases with
  | last => exact Or.inr rfl
  | cast i => exact Or.inl ⟨⟨d, c, t, i⟩, rfl⟩

/-- A gap lies after a point or at the start of its side. -/
theorem eq_gapAfter_or_zero (g : L.Gap) :
    (∃ x, gapAfter L x = g) ∨ g = ⟨g.1, g.2.1, g.2.2.1, 0⟩ := by
  obtain ⟨d, c, t, i⟩ := g
  induction i using Fin.cases with
  | zero => exact Or.inr rfl
  | succ i => exact Or.inl ⟨⟨d, c, t, i⟩, rfl⟩

/-- Going back undoes going on. -/
theorem gapPrev_gapNext (g : L.Gap) : gapPrev L (gapNext L g) = g := by
  rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
  · rw [gapNext_gapBefore, gapPrev_gapAfter, L.chord_chord]
  · obtain ⟨d, c, t, i⟩ := g
    dsimp only at h
    rw [h, gapNext_last]
    cases c
    · simp only [firstOfNextSide, gapPrev_zero, lastOfPrevSide]
    · simp only [firstOfNextSide, gapPrev_zero, lastOfPrevSide]
      have he := Γ.rot.symm_apply_apply d
      refine gap_ext L he ?_
      simp only [Fin.val_last]
      exact congrArg (fun d => Γ.sidePoints L.mid L.corner d true t) he

/-- Going on undoes going back. -/
theorem gapNext_gapPrev (g : L.Gap) : gapNext L (gapPrev L g) = g := by
  rcases eq_gapAfter_or_zero L g with ⟨x, rfl⟩ | h
  · rw [gapPrev_gapAfter, gapNext_gapBefore, L.chord_chord]
  · obtain ⟨d, c, t, i⟩ := g
    dsimp only at h
    rw [h, gapPrev_zero]
    cases c
    · simp only [lastOfPrevSide, gapNext_last, firstOfNextSide]
      exact gap_ext L (Γ.rot.apply_symm_apply d) rfl
    · simp only [lastOfPrevSide, gapNext_last, firstOfNextSide]

/-- Going on stays in one sheet. -/
theorem sheet_gapNext (g : L.Gap) : (gapNext L g).2.2.1 = g.2.2.1 := by
  rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
  · rw [gapNext_gapBefore]
    exact L.chord_sheet x
  · obtain ⟨d, c, t, i⟩ := g
    dsimp only at h
    rw [h, gapNext_last]
    cases c <;> rfl

/-- Going back stays in one sheet. -/
theorem sheet_gapPrev (g : L.Gap) : (gapPrev L g).2.2.1 = g.2.2.1 := by
  conv_rhs => rw [← gapNext_gapPrev L g]
  rw [sheet_gapNext]

/-- Going on stays at one vertex. -/
theorem vert_gapNext (g : L.Gap) : Γ.vert (gapNext L g).1 = Γ.vert g.1 := by
  rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
  · rw [gapNext_gapBefore]
    exact L.chord_vert x
  · obtain ⟨d, c, t, i⟩ := g
    dsimp only at h
    rw [h, gapNext_last]
    cases c
    · rfl
    · exact Γ.vert_rot_apply d

/-- The turn of the cut surface: back round the region in the top sheet, on in the bottom one. -/
def cutTurn : Equiv.Perm L.Gap where
  toFun g := if g.2.2.1 then gapPrev L g else gapNext L g
  invFun g := if g.2.2.1 then gapNext L g else gapPrev L g
  left_inv g := by
    rcases Bool.eq_false_or_eq_true g.2.2.1 with h | h
    · dsimp only
      rw [if_pos h, if_pos ((sheet_gapPrev L g).trans h), gapNext_gapPrev]
    · dsimp only
      rw [if_neg (ne_true_of_eq_false h),
        if_neg (ne_true_of_eq_false ((sheet_gapNext L g).trans h)), gapPrev_gapNext]
  right_inv g := by
    rcases Bool.eq_false_or_eq_true g.2.2.1 with h | h
    · dsimp only
      rw [if_pos h, if_pos ((sheet_gapNext L g).trans h), gapPrev_gapNext]
    · dsimp only
      rw [if_neg (ne_true_of_eq_false h),
        if_neg (ne_true_of_eq_false ((sheet_gapPrev L g).trans h)), gapNext_gapPrev]

/-- The turn in the top sheet. -/
theorem cutTurn_of_top {g : L.Gap} (h : g.2.2.1 = true) : cutTurn L g = gapPrev L g := by
  simp [cutTurn, h]

/-- The turn in the bottom sheet. -/
theorem cutTurn_of_bottom {g : L.Gap} (h : g.2.2.1 = false) : cutTurn L g = gapNext L g := by
  simp [cutTurn, h]

/-- The turn stays in one sheet. -/
theorem sheet_cutTurn (g : L.Gap) : (cutTurn L g).2.2.1 = g.2.2.1 := by
  rcases Bool.eq_false_or_eq_true g.2.2.1 with h | h
  · rw [cutTurn_of_top L h, sheet_gapPrev]
  · rw [cutTurn_of_bottom L h, sheet_gapNext]

/-- The turn stays at one vertex. -/
theorem vert_cutTurn (g : L.Gap) : Γ.vert (cutTurn L g).1 = Γ.vert g.1 := by
  rcases Bool.eq_false_or_eq_true g.2.2.1 with h | h
  · rw [cutTurn_of_top L h]
    conv_rhs => rw [← gapNext_gapPrev L g]
    rw [vert_gapNext]
  · rw [cutTurn_of_bottom L h, vert_gapNext]

/-- Across the ends of a side: the order is kept across a corner. -/
theorem joinGap_corner (d : D) (t : Bool) (i : Fin (L.corner d + 1)) :
    L.joinGap ⟨d, true, t, i⟩ = ⟨d, true, !t, i⟩ :=
  rfl

/-- Across the last gap of a middle lies the first one of the other end. -/
theorem joinGap_mid_last (d : D) (t : Bool) :
    L.joinGap ⟨d, false, t, Fin.last _⟩ = ⟨Γ.flip d, false, t, 0⟩ := by
  exact gap_ext L rfl (by simp [Fin.rev_last])

/-- Crossing twice comes back. -/
theorem joinGap_joinGap (g : L.Gap) : L.joinGap (L.joinGap g) = g := by
  rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
  · rcases hc : x.2.1 with _ | _
    · rw [joinGap_gapBefore, hc, if_neg Bool.false_ne_true, joinGap_gapAfter,
          CombinatorialMapB.joinPoint_side, hc,
        if_neg Bool.false_ne_true, joinPoint_joinPoint]
    · rw [joinGap_gapBefore, hc, if_pos rfl, joinGap_gapBefore, CombinatorialMapB.joinPoint_side,
          hc, if_pos rfl,
        joinPoint_joinPoint]
  · obtain ⟨d, c, t, i⟩ := g
    dsimp only at h
    rw [h]
    cases c
    · rw [joinGap_mid_last, joinGap_mid_zero, Γ.flip_flip]
    · simp only [joinGap_corner]
      rw [show (!!t) = t from Bool.not_not t]

/-- Crossing a gap changes the gap. -/
theorem joinGap_ne : ∀ g : L.Gap, L.joinGap g ≠ g
  | ⟨_, true, t, _⟩, h => Bool.not_ne_self t (congrArg (fun z : L.Gap => z.2.2.1) h)
  | ⟨d, false, _, _⟩, h => Γ.flip_ne d (congrArg (fun z : L.Gap => z.1) h)

/-- The crossing of gaps as a permutation. -/
def joinGapPerm : Equiv.Perm L.Gap :=
  Function.Involutive.toPerm L.joinGap (joinGap_joinGap L)

/-- The dart of the cut surface from which the side of a curve at a point is followed. -/
def sideGap (x : Γ.SidePoint L.mid L.corner) : L.Gap :=
  if x.2.2.1 then gapBefore L x else gapAfter L x

/-- The dart of the cut surface from which the rim is followed at the end of a side. -/
def rimGap (k : D × Bool × Bool) : L.Gap :=
  ⟨k.1, k.2.1, k.2.2, if k.2.2 then Fin.last _ else 0⟩

/-- The faces along the curves: one step is a chord after a crossing of a side. -/
theorem cutTurn_join_sideGap (x : Γ.SidePoint L.mid L.corner) :
    cutTurn L (joinGapPerm L (sideGap L x)) = sideGap L (L.chord (joinPoint x)) := by
  obtain ⟨d, c, t, i⟩ := x
  have hj : ∀ g, joinGapPerm L g = L.joinGap g := fun _ => rfl
  rw [hj, sideGap, sideGap, L.chord_sheet]
  cases t <;> cases c <;>
    simp only [Bool.false_eq_true, if_false, if_true, joinGap_gapBefore, joinGap_gapAfter]
  · rw [cutTurn_of_bottom L rfl, gapNext_gapBefore]
    rfl
  · rw [cutTurn_of_top L rfl, gapPrev_gapAfter]
    rfl
  · rw [cutTurn_of_top L rfl, gapPrev_gapAfter]
    rfl
  · rw [cutTurn_of_bottom L rfl, gapNext_gapBefore]
    rfl

/-- The step round the rim from the dart of a side. -/
def rimStep : D × Bool × Bool → D × Bool × Bool
  | (d, false, true) => (Γ.rot.symm (Γ.flip d), true, true)
  | (d, true, true) => (Γ.rot d, false, false)
  | (d, false, false) => (Γ.flip d, true, false)
  | (d, true, false) => (d, false, true)

/-- The faces round the rim. -/
theorem cutTurn_join_rimGap (k : D × Bool × Bool) :
    cutTurn L (joinGapPerm L (rimGap L k)) = rimGap L (rimStep (Γ := Γ) k) := by
  have hj : ∀ g, joinGapPerm L g = L.joinGap g := fun _ => rfl
  rw [hj]
  obtain ⟨d, c, t⟩ := k
  cases t <;> cases c <;>
    simp only [rimGap, rimStep, Bool.false_eq_true, if_false, if_true, joinGap_mid_last,
      joinGap_mid_zero, joinGap_corner]
  · rw [cutTurn_of_bottom L rfl, gapNext_last]
    rfl
  · rw [cutTurn_of_top L rfl]
    exact gapPrev_zero L d true true
  · rw [cutTurn_of_top L rfl, gapPrev_zero]
    rfl
  · rw [cutTurn_of_bottom L rfl]
    exact gapNext_last L d true false

/-- Every gap starts a step along exactly one side of a curve or round the rim. -/
noncomputable def gapEquiv : Γ.SidePoint L.mid L.corner ⊕ D × Bool × Bool ≃ L.Gap :=
  Equiv.ofBijective (Sum.elim (sideGap L) (rimGap L)) <| by
    constructor
    · rintro (⟨d, c, t, i⟩ | ⟨d, c, t⟩) (⟨d', c', t', i'⟩ | ⟨d', c', t'⟩) h <;>
        cases t <;> cases t' <;> obtain ⟨rfl, h₁⟩ := Sigma.mk.inj h <;>
        obtain ⟨rfl, h₂⟩ := Sigma.mk.inj (eq_of_heq h₁) <;>
        obtain ⟨h₃, h₄⟩ := Sigma.mk.inj (eq_of_heq h₂) <;>
        first
        | exact Bool.noConfusion h₃
        | (have h₅ := congrArg Fin.val (eq_of_heq h₄)
           simp [Fin.ext_iff] at h₅ ⊢ <;> omega)
    · intro g
      obtain ⟨d, c, t, i⟩ := g
      cases t
      · induction i using Fin.cases with
        | zero => exact ⟨Sum.inr (d, c, false), rfl⟩
        | succ i => exact ⟨Sum.inl ⟨d, c, false, i⟩, by simp [sideGap, gapAfter]⟩
      · induction i using Fin.lastCases with
        | last => exact ⟨Sum.inr (d, c, true), rfl⟩
        | cast i => exact ⟨Sum.inl ⟨d, c, true, i⟩, by simp [sideGap, gapBefore]⟩

end LatticeConjectures
