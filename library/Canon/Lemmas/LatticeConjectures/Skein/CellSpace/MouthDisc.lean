import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Flags
import Canon.Lemmas.LatticeConjectures.Skein.Model.MouthRim
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# The flags round a leg fill the mouth of the leg

Each flag at a dart has a triangle in the cross-section of the edge, with the barycentres of the
two-cell and of the three-cell as corners besides the centre. Its outer side is laid along the arc
of the rim from the point of the flag to the place half way to the neighbour on its side, and the
triangles are cones over these arcs. Near the centre the offsets of the arcs depend on the
numbers of points only.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.flagRim`: the arc of a flag.
* `LatticeConjectures.PlaquetteCurves.mouthPoint`: the triangle of a flag in the mouth.
* `LatticeConjectures.PlaquetteCurves.edgeCellPoint`: the edge cell in straightened coordinates.

## Main results

* `LatticeConjectures.PlaquetteCurves.mouthPoint_eq_iff`: the triangles meet along their sides.
* `LatticeConjectures.PlaquetteCurves.exists_mouthPoint_eq`: they fill the mouth.
* `LatticeConjectures.PlaquetteCurves.mouthPoint_otherEnd`: at the other end the mouth is mirrored.
* `LatticeConjectures.PlaquetteCurves.edgeCellPoint_otherEnd`: the two halves of an edge meet.
-/

namespace LatticeConjectures.PlaquetteCurves

open CombinatorialMapB Function Set Skein

noncomputable section

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The coordinate on the rim of the arc of a flag, for the offset `δ top` on each sheet. -/
def flagArc (δ : Bool → ℝ) (f : L.Flag) (q : ℝ) : ℝ :=
  rimParam (δ f.1.1.2.2.1) (L.mid (Γ.edge f.1.1.1) f.1.1.2.2.1)
    (L.mid (Γ.edge f.1.1.1) !f.1.1.2.2.1) f.1.1.2.2.2 f.2 q

/-- The arc of a flag on the rim. -/
def flagRim (δ : Bool → ℝ) (f : L.Flag) (q : ℝ) : ℝ × ℝ :=
  rimPoint f.1.1.2.2.1 (L.flagArc δ f q)

/-- The offsets suit the points at a dart. -/
def IsArcOffset (δ : Bool → ℝ) (d : D) : Prop :=
  ∀ top, 0 < L.mid (Γ.edge d) top → IsRimOffset (δ top) (L.mid (Γ.edge d) top)

/-- The offsets at distance `σ` from the centre: up to one half they depend on the numbers of
points only, at the rim they are `δ`. -/
def mixedOffset (δ σ : ℝ) (d : D) (top : Bool) : ℝ :=
  (1 - max 0 (min 1 (2 * σ - 1))) * (1 / (4 * ((L.mid (Γ.edge d) top : ℝ) + 1))) +
    max 0 (min 1 (2 * σ - 1)) * δ

/-- The triangle of a flag in the mouth: `p` holds the coordinates of the two-cell and of the
three-cell, divided so that they sum to one on the rim. -/
def mouthPoint (δ : ℝ) (f : L.Flag) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2) • L.flagRim (L.mixedOffset δ (p.1 + p.2) f.1.1.1) f (p.2 / (p.1 + p.2))

/-- The edge cell in straightened coordinates, for the tails `tail` of the edges: `lam` is the
part of the vertex, one half at the mouth, and `p` is as for `mouthPoint`. -/
def edgeCellPoint (tail : E → D) (δ : ℝ) (f : L.Flag) (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if tail (Γ.edge f.1.1.1) = f.1.1.1 then
    (1 / 2 - lam, -4 * (L.mouthPoint δ f p).1, (L.mouthPoint δ f p).2)
  else (1 / 2 + lam, 4 * (L.mouthPoint δ f p).1, (L.mouthPoint δ f p).2)

variable {L} {δ : ℝ}

/-- Mixed offsets suit. -/
theorem isArcOffset_mixedOffset {d : D}
    (hδ : ∀ top, 0 < L.mid (Γ.edge d) top → IsRimOffset δ (L.mid (Γ.edge d) top)) (σ : ℝ) :
    L.IsArcOffset (L.mixedOffset δ σ d) d := by
  intro top htop
  obtain ⟨h₀, h₁, h₂⟩ := hδ top htop
  set m : ℝ := (L.mid (Γ.edge d) top : ℝ)
  set c := max 0 (min 1 (2 * σ - 1))
  have hc₀ : 0 ≤ c := le_max_left _ _
  have hc₁ : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hmid : 0 < 1 / (4 * (m + 1)) ∧ 1 / (4 * (m + 1)) < 1 ∧
      1 / (4 * (m + 1)) < 4 / 7 / (m + 1) := by
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hconv : ∀ {a b e : ℝ}, a < e → b < e → (1 - c) * a + c * b < e := by
    intro a b e ha hb
    rcases hc₀.lt_or_eq with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 hc₁) (sub_pos.2 ha).le, mul_pos h (sub_pos.2 hb)]
    · rw [← h]; simpa using ha
  refine ⟨?_, hconv hmid.2.1 h₁, fun h2 => hconv hmid.2.2 (h₂ h2)⟩
  have := hconv (neg_lt_zero.2 hmid.1) (neg_lt_zero.2 h₀)
  simp only [mixedOffset]
  linarith

/-- Near the centre the offsets depend on the numbers of points only. -/
theorem mixedOffset_of_le {σ : ℝ} (hσ : σ ≤ 1 / 2) (δ : ℝ) (d : D) (top : Bool) :
    L.mixedOffset δ σ d top = 1 / (4 * ((L.mid (Γ.edge d) top : ℝ) + 1)) := by
  rw [mixedOffset, max_eq_left ((min_le_right _ _).trans (by linarith))]
  ring

/-- On the rim the offsets are those given. -/
theorem mixedOffset_one (δ : ℝ) (d : D) (top : Bool) : L.mixedOffset δ 1 d top = δ := by
  norm_num [mixedOffset]

/-- The arc starts at the point, whatever the side. -/
theorem flagRim_zero (δ δ' : Bool → ℝ) (x : {x : Γ.SidePoint L.mid L.corner // x.2.1 = false})
    (s s' : Bool) : L.flagRim δ (x, s) 0 = L.flagRim δ' (x, s') 0 := by
  simp only [flagRim, flagArc, rimParam_zero]

/-- The arc ends at a place shared with the neighbour. -/
theorem flagRim_one (δ δ' : Bool → ℝ) :
    ∀ f : L.Flag, L.flagRim δ f 1 = L.flagRim δ' (L.otherCell f) 1
  | (⟨⟨d, false, top, i⟩, _⟩, true) => by
    have hi : (i : ℕ) < L.mid (Γ.edge d) top := i.isLt
    simp only [otherCell]
    split_ifs with h h' <;>
      simp only [flagRim, flagArc, rimParam_one, rimHalf, if_true, Bool.false_eq_true, if_false,
        Bool.not_not]
    · have e : L.mid (Γ.edge d) top = (i : ℕ) + 1 := by omega
      rw [← e, Nat.sub_add_cancel h', rimBefore_last (by omega), rimBefore_last h', rimEnd,
        if_pos h', rimEnd, if_pos (by omega)]
      exact rimPoint_two top (Or.inl rfl)
    · have e : L.mid (Γ.edge d) top = (i : ℕ) + 1 := by omega
      rw [← e, rimBefore_last (by omega), rimBefore, if_pos rfl, rimEnd, if_neg h']
      exact (rimPoint_four top).symm
  | (⟨⟨d, false, top, i⟩, _⟩, false) => by
    have hi : (i : ℕ) < L.mid (Γ.edge d) top := i.isLt
    simp only [otherCell]
    split_ifs with h h' <;>
      simp only [flagRim, flagArc, rimParam_one, rimHalf, if_true, Bool.false_eq_true, if_false,
        Bool.not_not]
    · rw [Nat.sub_add_cancel h]
    · rw [Nat.eq_zero_of_not_pos h, rimBefore, if_pos rfl, rimBefore, if_pos rfl, rimEnd,
        if_pos h', rimEnd, if_pos (by omega)]
      exact rimPoint_two top (Or.inr rfl)
    · rw [Nat.eq_zero_of_not_pos h, Nat.sub_add_cancel (by omega : 1 ≤ L.mid (Γ.edge d) top),
        rimBefore, if_pos rfl, rimBefore_last (by omega), rimEnd, if_neg h']
      exact rimPoint_four top
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The point of an arc is in the range of its sheet. -/
theorem flagArc_mem {δ : Bool → ℝ} (f : L.Flag) (hδ : L.IsArcOffset δ f.1.1.1) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    L.flagArc δ f q ∈ Icc (-rimEnd (L.mid (Γ.edge f.1.1.1) !f.1.1.2.2.1))
      (rimEnd (L.mid (Γ.edge f.1.1.1) !f.1.1.2.2.1)) := by
  obtain ⟨⟨⟨d, c, top, i⟩, hc⟩, s⟩ := f
  obtain rfl : c = false := hc
  have hi : (i : ℕ) < L.mid (Γ.edge d) top := i.isLt
  have hm := Nat.zero_lt_of_lt hi
  have hδ' := hδ top hm
  have h := rimParam_mem (m' := L.mid (Γ.edge d) !top) hδ' hi hq
  have hlo := (rimBefore_mem (m' := L.mid (Γ.edge d) !top) hδ' hm hi.le).1
  have hhi := (rimBefore_mem (m' := L.mid (Γ.edge d) !top) hδ' hm (Nat.succ_le_of_lt hi)).2
  have hb := rimBefore_lt (m' := L.mid (Γ.edge d) !top) hδ' hi
  cases s <;> constructor <;> simp only [flagArc] <;>
    linarith [h.1.1, h.1.2, h.2.1, h.2.2, hδ'.1]

/-- The arcs at one dart meet only at their points and at their shared ends. -/
theorem flagRim_eq_iff {δ : Bool → ℝ} {f g : L.Flag} (hδ : L.IsArcOffset δ f.1.1.1)
    (hd : g.1.1.1 = f.1.1.1) {q q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1) :
    L.flagRim δ f q = L.flagRim δ g q' ↔
      q = q' ∧ (g = f ∨ q = 0 ∧ g = L.change 3 f ∨ q = 1 ∧ g = L.change 2 f) := by
  constructor
  · intro h
    obtain ⟨⟨⟨d, c, top, i⟩, hc⟩, s⟩ := f
    obtain ⟨⟨⟨d', c', top', j⟩, hc'⟩, s'⟩ := g
    obtain rfl : c = false := hc
    obtain rfl : c' = false := hc'
    obtain rfl : d' = d := hd
    have hi : (i : ℕ) < L.mid (Γ.edge d') top := i.isLt
    have hj : (j : ℕ) < L.mid (Γ.edge d') top' := j.isLt
    have hδt := hδ top (Nat.zero_lt_of_lt hi)
    have hδt' := hδ top' (Nat.zero_lt_of_lt hj)
    rcases rimPoint_eq_cases (n := L.mid (Γ.edge d')) (top := top) (top' := top')
        (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hj)
        (flagArc_mem (⟨⟨d', false, top, i⟩, rfl⟩, s) hδ hq)
        (flagArc_mem (⟨⟨d', false, top', j⟩, rfl⟩, s') hδ hq') h with
      ⟨rfl, e⟩ | ⟨rfl, e, hend⟩ | ⟨rfl, hn, hend⟩
    · rcases rimParam_eq_cases hδt hi hj hq hq' e with
        ⟨hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, ⟨hs, hs', hij⟩ | ⟨hs, hs', hij⟩⟩
      · exact ⟨rfl, Or.inl (L.flag_ext rfl rfl hij.symm rfl)⟩
      · refine ⟨rfl, ?_⟩
        rcases Bool.eq_or_eq_not s' s with rfl | rfl
        · exact Or.inl (L.flag_ext rfl rfl hij.symm rfl)
        · exact Or.inr (Or.inl ⟨rfl, L.flag_ext rfl rfl hij.symm rfl⟩)
      · obtain rfl : s = true := hs
        obtain rfl : s' = false := hs'
        refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        rw [show L.change 2 = L.otherCell from rfl]
        simp only [otherCell]
        rw [dif_pos (by omega : (i : ℕ) + 1 < L.mid (Γ.edge d') top)]
        exact L.flag_ext rfl rfl hij rfl
      · obtain rfl : s = false := hs
        obtain rfl : s' = true := hs'
        refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        rw [show L.change 2 = L.otherCell from rfl]
        simp only [otherCell]
        rw [if_pos (by omega : 0 < (i : ℕ))]
        exact L.flag_ext rfl rfl (by simp only; omega) rfl
    · have hb : 0 < L.mid (Γ.edge d') (!top) := by omega
      have hT : rimEnd (L.mid (Γ.edge d') !!top) = rimEnd (L.mid (Γ.edge d') !top) := by
        rw [Bool.not_not, rimEnd, rimEnd, if_pos hb, if_pos (by omega)]
      simp only [flagArc] at e hend
      rcases hend with hend | hend
      · obtain ⟨h₁, h₂, rfl⟩ := rimParam_eq_end hδt hi hq hend
        obtain ⟨h₁', h₂', rfl⟩ := rimParam_eq_end hδt' hj hq' (e.symm.trans (hend.trans hT.symm))
        obtain rfl : s = true := h₂
        obtain rfl : s' = true := h₂'
        dsimp only at h₁ h₁'
        refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        rw [show L.change 2 = L.otherCell from rfl]
        simp only [otherCell]
        rw [dif_neg (by omega), dif_pos hb]
        exact L.flag_ext rfl rfl (by simp only; omega) rfl
      · obtain ⟨h₁, h₂, rfl⟩ := rimParam_eq_neg_end hδt hi hq hend
        obtain ⟨h₁', h₂', rfl⟩ := rimParam_eq_neg_end hδt' hj hq'
          (e.symm.trans (hend.trans (by rw [hT])))
        obtain rfl : s = false := h₂
        obtain rfl : s' = false := h₂'
        refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        rw [show L.change 2 = L.otherCell from rfl]
        simp only [otherCell]
        rw [if_neg (by omega), dif_pos hb]
        exact L.flag_ext rfl rfl (by simp only; omega) rfl
    · simp only [flagArc] at hend
      rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨h₁, h₂, rfl⟩ := rimParam_eq_end hδt hi hq ha
        obtain ⟨h₁', h₂', rfl⟩ := rimParam_eq_neg_end hδt hj hq' hb
        obtain rfl : s = true := h₂
        obtain rfl : s' = false := h₂'
        dsimp only at h₁ h₁'
        refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        rw [show L.change 2 = L.otherCell from rfl]
        simp only [otherCell]
        rw [dif_neg (by omega), dif_neg (by omega : ¬0 < L.mid (Γ.edge d') (!top))]
        exact L.flag_ext rfl rfl h₁' rfl
      · obtain ⟨h₁, h₂, rfl⟩ := rimParam_eq_neg_end hδt hi hq ha
        obtain ⟨h₁', h₂', rfl⟩ := rimParam_eq_end hδt hj hq' hb
        obtain rfl : s = false := h₂
        obtain rfl : s' = true := h₂'
        dsimp only at h₁ h₁'
        refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        rw [show L.change 2 = L.otherCell from rfl]
        simp only [otherCell]
        rw [if_neg (by omega), dif_neg (by omega : ¬0 < L.mid (Γ.edge d') (!top))]
        exact L.flag_ext rfl rfl (by simp only; omega) rfl
  · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · exact L.flagRim_zero δ δ f.1 f.2 _
    · exact L.flagRim_one δ δ f

/-- The rim lies on the boundary of the rectangle. -/
theorem gauge_rimPoint (top : Bool) {ω : ℝ} (h : ω ∈ Icc (-4 : ℝ) 4) :
    max (32 / 7 * |(rimPoint top ω).1|) |(rimPoint top ω).2| = 1 := by
  wlog hpos : 0 ≤ ω generalizing ω with H
  · have := H (ω := -ω) ⟨by linarith [h.2], by linarith [h.1]⟩ (by linarith [not_le.1 hpos])
    rwa [rimPoint_neg, abs_neg] at this
  have hs : |if top then (1 : ℝ) else -1| = 1 := by cases top <;> simp
  rcases le_total ω 1 with h1 | h1
  · rw [rimPoint_of_abs_le_one top (abs_le.2 ⟨by linarith, h1⟩), hs, max_eq_right]
    rw [abs_mul, abs_of_nonneg hpos]; norm_num; linarith
  rcases le_total ω 3 with h3 | h3
  · rw [rimPoint_of_mem_left top h1 h3, max_eq_left]
    · norm_num
    · rw [abs_mul, hs, one_mul]; norm_num; exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [rimPoint_of_mem_far top h3 h.2, abs_neg, hs, max_eq_right]
    rw [abs_mul, abs_of_nonneg (by linarith [h.2] : (0 : ℝ) ≤ 4 - ω)]; norm_num; linarith

/-- An arc lies on the boundary of the rectangle. -/
theorem gauge_flagRim {δ : Bool → ℝ} (f : L.Flag) (hδ : L.IsArcOffset δ f.1.1.1) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    max (32 / 7 * |(L.flagRim δ f q).1|) |(L.flagRim δ f q).2| = 1 := by
  refine gauge_rimPoint _ ⟨?_, ?_⟩ <;>
    rcases rimEnd_cases (L.mid (Γ.edge f.1.1.1) !f.1.1.2.2.1) with h | h <;>
    linarith [(flagArc_mem f hδ hq).1, (flagArc_mem f hδ hq).2, h.2]

variable (hδ : ∀ d top, 0 < L.mid (Γ.edge d) top → IsRimOffset δ (L.mid (Γ.edge d) top))

/-- The ratio on the rim of a point of a triangle. -/
theorem div_add_mem {p : ℝ × ℝ} (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    p.2 / (p.1 + p.2) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

include hδ in
/-- The distance of a point of a triangle from the centre. -/
theorem gauge_mouthPoint (f : L.Flag) {p : ℝ × ℝ} (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    max (32 / 7 * |(L.mouthPoint δ f p).1|) |(L.mouthPoint δ f p).2| = p.1 + p.2 := by
  simp only [mouthPoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
    abs_of_nonneg (add_nonneg h₁ h₂)]
  rw [mul_left_comm, ← mul_max_of_nonneg _ _ (add_nonneg h₁ h₂),
    gauge_flagRim f (isArcOffset_mixedOffset (hδ _) _) (div_add_mem h₁ h₂), mul_one]

include hδ in
/-- The triangles at one dart meet only along their sides. -/
theorem mouthPoint_eq_iff {f g : L.Flag} (hd : g.1.1.1 = f.1.1.1) {p p' : ℝ × ℝ}
    (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) (h₁' : 0 ≤ p'.1) (h₂' : 0 ≤ p'.2) :
    L.mouthPoint δ f p = L.mouthPoint δ g p' ↔ p = p' ∧
      (g = f ∨ p.2 = 0 ∧ g = L.change 3 f ∨ p.1 = 0 ∧ g = L.change 2 f ∨ p = 0) := by
  constructor
  · intro h
    have hsum : p.1 + p.2 = p'.1 + p'.2 := by
      rw [← gauge_mouthPoint hδ f h₁ h₂, h, gauge_mouthPoint hδ g h₁' h₂']
    rcases (add_nonneg h₁ h₂).lt_or_eq with hpos | h0
    · simp only [mouthPoint, ← hsum, hd] at h
      have hr := smul_right_injective (ℝ × ℝ) hpos.ne' h
      obtain ⟨hqq, hc⟩ := (flagRim_eq_iff (isArcOffset_mixedOffset (hδ _) _) hd
        (div_add_mem h₁ h₂) (hsum ▸ div_add_mem h₁' h₂')).1 hr
      have e₂ : p.2 = p'.2 := by
        field_simp at hqq
        linarith
      refine ⟨Prod.ext (by linarith) e₂, ?_⟩
      rcases hc with hg | ⟨h0, hg⟩ | ⟨h1, hg⟩
      · exact Or.inl hg
      · exact Or.inr (Or.inl ⟨by simpa [hpos.ne'] using h0, hg⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by field_simp at h1; linarith, hg⟩))
    · have hp : p = 0 := Prod.ext (by simp; linarith) (by simp; linarith)
      refine ⟨hp.trans (Prod.ext ?_ ?_).symm, Or.inr (Or.inr (Or.inr hp))⟩ <;> simp <;> linarith
  · rintro ⟨rfl, rfl | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | rfl⟩
    · rfl
    · simp only [mouthPoint, hd, h0, zero_div]
      exact congrArg _ (L.flagRim_zero _ _ f.1 f.2 _)
    · simp only [mouthPoint, hd, h0, zero_add]
      rcases h₂.lt_or_eq with hpos | h00
      · rw [div_self hpos.ne']
        exact congrArg _ (L.flagRim_one _ _ f)
      · simp [← h00]
    · simp [mouthPoint]

/-- The triangles at a dart with points fill the mouth. -/
theorem exists_mouthPoint_eq (δ : ℝ) {d : D} (hd : ∃ top, 0 < L.mid (Γ.edge d) top) {X Z : ℝ}
    (hX : |X| ≤ 7 / 32) (hZ : |Z| ≤ 1) :
    ∃ (f : L.Flag) (p : ℝ × ℝ), f.1.1.1 = d ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 ∧
      L.mouthPoint δ f p = (X, Z) := by
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = max (32 / 7 * |X|) |Z| := ⟨_, rfl⟩
  have hX' : 32 / 7 * |X| ≤ σ := hσdef ▸ le_max_left _ _
  have hZ' : |Z| ≤ σ := hσdef ▸ le_max_right _ _
  have hσ : σ ≤ 1 := hσdef ▸ max_le (by linarith) hZ
  have hσ0 : 0 ≤ σ := le_trans (abs_nonneg _) hZ'
  rcases hσ0.lt_or_eq with hpos | hzero
  · have hbd : |X / σ| ≤ 7 / 32 ∧ |Z / σ| ≤ 1 ∧ (|X / σ| = 7 / 32 ∨ |Z / σ| = 1) := by
      simp only [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, div_eq_iff hpos.ne']
      refine ⟨by linarith, by linarith, ?_⟩
      rcases max_choice (32 / 7 * |X|) |Z| with e | e <;> rw [e] at hσdef
      · left; linarith
      · right; linarith
    obtain ⟨top, ω, htop, hω, he⟩ := exists_rimPoint_eq (n := L.mid (Γ.edge d)) hd hbd
    obtain ⟨i, s, q, hi, hq, hω'⟩ :=
      exists_rimParam_eq (m' := L.mid (Γ.edge d) !top) (L.mixedOffset δ σ d top) htop hω
    refine ⟨(⟨⟨d, false, top, ⟨i, hi⟩⟩, rfl⟩, s), ((1 - q) * σ, q * σ), rfl,
      mul_nonneg (by linarith [hq.2]) hpos.le, mul_nonneg hq.1 hpos.le,
      by simp only; linarith, ?_⟩
    have e1 : (1 - q) * σ + q * σ = σ := by ring
    simp only [mouthPoint, e1, mul_div_cancel_right₀ q hpos.ne', flagRim, flagArc, hω', he]
    exact Prod.ext (mul_div_cancel₀ X hpos.ne') (mul_div_cancel₀ Z hpos.ne')
  · obtain ⟨top, htop⟩ := hd
    refine ⟨(⟨⟨d, false, top, ⟨0, htop⟩⟩, rfl⟩, true), 0, rfl, le_rfl, le_rfl, by simp, ?_⟩
    have hX0 : X = 0 := abs_eq_zero.1 (by linarith [abs_nonneg X])
    have hZ0 : Z = 0 := abs_eq_zero.1 (by linarith [abs_nonneg Z])
    simp [mouthPoint, hX0, hZ0, Prod.ext_iff]

include hδ in
/-- A triangle is drawn continuously. -/
theorem continuousOn_mouthPoint (f : L.Flag) :
    ContinuousOn (L.mouthPoint δ f) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  intro p hp
  rcases (add_nonneg hp.1 hp.2).lt_or_eq with hpos | h0
  · refine ContinuousAt.continuousWithinAt ?_
    have hq : ContinuousAt (fun p : ℝ × ℝ => p.2 / (p.1 + p.2)) p :=
      continuousAt_snd.div (continuousAt_fst.add continuousAt_snd) hpos.ne'
    refine (continuousAt_fst.add continuousAt_snd).smul
      ((continuous_rimPoint _).continuousAt.comp ?_)
    have hparam : Continuous fun a : ℝ × ℝ => rimParam a.1 (L.mid (Γ.edge f.1.1.1) f.1.1.2.2.1)
        (L.mid (Γ.edge f.1.1.1) !f.1.1.2.2.1) f.1.1.2.2.2 f.2 a.2 := by
      refine continuous_if_le continuous_snd continuous_const ?_ ?_ fun a ha => ?_
      · cases f.2 <;> simp only [Bool.false_eq_true, if_true, if_false] <;> fun_prop
      · cases f.2 <;> simp only [Bool.false_eq_true, if_true, if_false] <;> fun_prop
      · rw [ha]; ring
    have hmix : Continuous fun p : ℝ × ℝ =>
        L.mixedOffset δ (p.1 + p.2) f.1.1.1 f.1.1.2.2.1 := by
      unfold mixedOffset
      fun_prop
    exact hparam.continuousAt.comp (hmix.continuousAt.prodMk hq)
  · have hp0 : p = 0 := Prod.ext (by simp; linarith [hp.1, hp.2]) (by simp; linarith [hp.1, hp.2])
    subst hp0
    have hz : L.mouthPoint δ f 0 = 0 := by simp [mouthPoint]
    rw [ContinuousWithinAt, hz]
    refine squeeze_zero_norm' (a := fun p : ℝ × ℝ => |p.1 + p.2|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have := gauge_mouthPoint hδ f hp.1 hp.2
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hp.1 hp.2)]
      refine max_le ?_ (this ▸ le_max_right _ _)
      linarith [abs_nonneg (L.mouthPoint δ f p).1, le_max_left (32 / 7 * |(L.mouthPoint δ f p).1|)
        |(L.mouthPoint δ f p).2|]
    · exact ((continuous_fst.add continuous_snd).abs.tendsto' _ _ (by simp)).mono_left
        nhdsWithin_le_nhds

/-- At the other end of the edge the mouth is mirrored. -/
theorem mouthPoint_otherEnd (δ : ℝ) : ∀ (f : L.Flag) (p : ℝ × ℝ),
    L.mouthPoint δ (L.otherEnd f) p =
      (-(L.mouthPoint δ f p).1, (L.mouthPoint δ f p).2)
  | (⟨⟨d, false, top, i⟩, hc⟩, s), p => by
    have he : Γ.edge (Γ.flip d) = Γ.edge d := ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)).symm
    have hi : (i : ℕ) < L.mid (Γ.edge d) top := i.isLt
    have key : ∀ (m m' a b : ℕ) (δ' q : ℝ), a + b + 1 = m →
        rimParam δ' m m' b (!s) q = -rimParam δ' m m' a s q := by
      intro m m' a b δ' q hab
      have hpos : ∀ a b : ℕ, a + b + 1 = m → rimPos m b = -rimPos m a := fun a b h => by
        have h' : (a : ℝ) + b + 1 = m := by exact_mod_cast h
        simp only [rimPos]
        field_simp
        linarith
      have hhalf : ∀ a b : ℕ, a + b = m → 0 < m → rimBefore m m' b = -rimBefore m m' a := by
        intro a b h hm
        unfold rimBefore
        rcases a with _ | a <;> rcases b with _ | b
        · omega
        · rw [if_neg (by omega), if_neg (by omega), if_pos rfl, neg_neg]
        · rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
        · rw [if_neg (Nat.succ_ne_zero a), if_neg (Nat.succ_ne_zero b), if_pos (by omega),
            if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
            hpos (a + 1) b (by omega), hpos a (b + 1) (by omega)]
          ring
      have hh : rimHalf m m' b (!s) = -rimHalf m m' a s := by
        cases s
        · exact hhalf a (b + 1) (by omega) (by omega)
        · exact hhalf (a + 1) b (by omega) (by omega)
      simp only [rimParam, hh, hpos a b hab]
      cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true,
        if_false] <;> split_ifs <;> ring
    simp only [otherEnd, joinPoint, mouthPoint, flagRim, flagArc, mixedOffset, Fin.val_cast,
      Fin.val_rev, he, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [key _ _ (i : ℕ) _ _ _ (by omega), rimPoint_neg]
    ext <;> simp
  | (⟨⟨_, true, _, _⟩, h⟩, _), _ => nomatch h

/-- The two halves of an edge meet at its middle. -/
theorem edgeCellPoint_otherEnd (tail : E → D) (htail : ∀ e, Γ.edge (tail e) = e) (δ : ℝ)
    (f : L.Flag) (p : ℝ × ℝ) :
    L.edgeCellPoint tail δ (L.otherEnd f) 0 p = L.edgeCellPoint tail δ f 0 p := by
  have hd := L.dart_otherEnd f
  have he : Γ.edge (Γ.flip f.1.1.1) = Γ.edge f.1.1.1 :=
    ((Γ.edge_eq_iff _ _).2 (Or.inr rfl)).symm
  have hne := Γ.flip_ne f.1.1.1
  simp only [edgeCellPoint, hd, he, L.mouthPoint_otherEnd]
  rcases (Γ.edge_eq_iff f.1.1.1 (tail (Γ.edge f.1.1.1))).1 (htail _).symm with e | e <;>
    simp [e, hne, hne.symm]

end

end LatticeConjectures.PlaquetteCurves
