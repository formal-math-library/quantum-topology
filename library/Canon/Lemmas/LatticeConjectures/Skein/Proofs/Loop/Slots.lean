/-
The places to which the points of a loop move beside a state.
-/
import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarPieces

/-!
# The slots of the points of a loop

When a loop is pushed beside the state of a drawing, the points of each sheet of a hexagon keep
their order: in the body of the vertex the two sheets go into two intervals left of the coupon,
on a leg into two intervals left of the ribbon seen from its tail, and at a corner the two sides
of a point go to the two sides of its place, the side from which the curve leaves the vertex to
the right.

## Main definitions

* `LatticeConjectures.Skein.bodySlot`: the places in the body of a vertex.
* `LatticeConjectures.Skein.ThickGraph.cornerSlot`: the places round a corner, at a height across
  the sheets.
* `LatticeConjectures.Skein.ThickGraph.legSlot`: the places on a leg.
* `LatticeConjectures.Skein.ThickGraph.slotEnd`: the place of a point at the top of a vertex.

## Main results

* `LatticeConjectures.Skein.ThickGraph.slotEnd_lt_slotEnd`: in a sheet the order is kept.
* `LatticeConjectures.Skein.ThickGraph.slotEnd_injective`: different points of a vertex have
  different places.
* `LatticeConjectures.Skein.ThickGraph.slotEnd_ne_legPosition`: no place is that of a ribbon.
-/

open CombinatorialMapB Set
open LatticeConjectures.Modular (isExit pointCurve pointLabel pointLabel_joinPoint)

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The place in the body of a vertex of a point of a sheet at `X` across. -/
def bodySlot (top : Bool) (X : ℝ) : ℝ :=
  (if top then -(21 / 16) else -(23 / 16)) + X / 64

/-- In the body the places lie in an interval for each sheet, left of the coupon. -/
theorem bodySlot_mem (top : Bool) {X : ℝ} (hX : X ∈ Ioo (-2 : ℝ) 2) :
    bodySlot top X ∈
      if top then Ioo (-(43 / 32) : ℝ) (-(41 / 32)) else Ioo (-(47 / 32) : ℝ) (-(45 / 32)) := by
  cases top <;> simp only [bodySlot, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> linarith [hX.1, hX.2]

/-- In the body the two sheets are apart. -/
theorem bodySlot_false_lt_true {X X' : ℝ} (hX : X ∈ Ioo (-2 : ℝ) 2) (hX' : X' ∈ Ioo (-2 : ℝ) 2) :
    bodySlot false X < bodySlot true X' := by
  have h := bodySlot_mem false hX
  have h' := bodySlot_mem true hX'
  simp only [Bool.false_eq_true, if_false, if_true] at h h'
  linarith [h.2, h'.1]

/-- The middle of the place of a corner: the outer corner moves inwards. -/
def cornerBase (X : ℝ) : ℝ :=
  if X < -(5 / 4) then -(11 / 8) + (X + 3 / 2) / 4 else X

/-- The middles of the places of corners grow, by at least a quarter of the difference. -/
theorem quarter_le_cornerBase_sub {X X' : ℝ} (h : X ≤ X')
    (hX' : X' ∈ Ioo (-(7 / 4) : ℝ) (-(5 / 4)) ∨ -(3 / 4) ≤ X') :
    (X' - X) / 4 ≤ cornerBase X' - cornerBase X := by
  unfold cornerBase
  split_ifs with h₁ h₂ h₂
  · linarith
  · linarith
  · rcases hX' with ⟨-, h'⟩ | h' <;> linarith
  · linarith

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The slope across the sheets of the place of a corner: the sheet from which the curve leaves
the vertex goes to the right. -/
def cornerTilt (q : Γ.SidePoint L.mid L.corner) : ℝ :=
  (if isExit L q then sheetSign q else -sheetSign q) * G.collarGap L / 16

/-- The place of a point of a corner at the height `z` across the sheets. -/
def cornerSlot (q : Γ.SidePoint L.mid L.corner) (z : ℝ) : ℝ :=
  cornerBase (G.pointAcross q) + G.cornerTilt L q * z

/-- The place of a point of a leg: left of the ribbon seen from its tail. -/
def legSlot (q : Γ.SidePoint L.mid L.corner) : ℝ :=
  legPosition Γ G.base q.1 +
    (if G.tail (Γ.edge q.1) = q.1 then -1 else 1) * (if q.2.2.1 then 1 / 16 else 5 / 32) +
      (G.pointAcross q - legPosition Γ G.base q.1) / 4

/-- The place of a point at the top of its vertex. -/
def slotEnd (q : Γ.SidePoint L.mid L.corner) : ℝ :=
  if q.2.1 then G.cornerSlot L q (sheetSign q / 2) else G.legSlot L q

variable {G L}

/-- The two sides of a point of a corner have one slot. -/
theorem cornerSlot_joinPoint {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = true) (z : ℝ) :
    G.cornerSlot L (joinPoint q) z = G.cornerSlot L q z := by
  have hs : sheetSign (joinPoint q) = -sheetSign q := by
    simp only [sheetSign, (joinPoint_corner hq).2.2]
    cases q.2.2.1 <;> simp
  have he : isExit L (joinPoint q) = !isExit L q :=
    congrArg Prod.snd (pointLabel_joinPoint (L := L) id q)
  simp only [cornerSlot, cornerTilt, G.pointAcross_joinPoint_corner hq, hs, he]
  cases isExit L q <;> simp

/-- The slope of a corner is small. -/
theorem abs_cornerTilt_mul_le (q : Γ.SidePoint L.mid L.corner) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |G.cornerTilt L q * z| ≤ G.collarGap L / 32 := by
  have h := (G.collarGap_spec L).1
  have : |G.cornerTilt L q| = G.collarGap L / 16 := by
    cases hq : isExit L q <;> rcases sheetSign_cases q with e | e <;>
      simp [cornerTilt, hq, e, abs_div, abs_of_pos h]
  rw [abs_mul, this]
  nlinarith [abs_nonneg z]

/-- Where the middle of the slot of a corner lies. -/
theorem cornerBase_pointAcross_cases {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = true) :
    (G.pointAcross q ∈ Ioo (-(7 / 4) : ℝ) (-(5 / 4)) ∧
        cornerBase (G.pointAcross q) ∈ Ioo (-(23 / 16) : ℝ) (-(21 / 16))) ∨
      (-(3 / 4) ≤ G.pointAcross q ∧ G.pointAcross q ≤ 3 / 4 ∧
        cornerBase (G.pointAcross q) = G.pointAcross q) := by
  have h := G.pointAcross_corner_mem hq
  rcases legPosition_cases (Γ := Γ) G.base q.1 with e | e | e <;> rw [e] at h
  · exact Or.inr ⟨by linarith [h.1], by linarith [h.2],
      if_neg (by linarith [h.1])⟩
  · exact Or.inr ⟨by linarith [h.1], by linarith [h.2],
      if_neg (by linarith [h.1])⟩
  · have hlt : G.pointAcross q < -(5 / 4) := by linarith [h.2]
    refine Or.inl ⟨⟨by linarith [h.1], hlt⟩, ?_⟩
    rw [cornerBase, if_pos hlt]
    constructor <;> linarith [h.1]

/-- The middles of the slots of two corners of a vertex in their order. -/
theorem cornerBase_pointAcross_lt {q q' : Γ.SidePoint L.mid L.corner}
    (hq' : q'.2.1 = true) {c : ℝ} (h : c ≤ G.pointAcross q' - G.pointAcross q) (hc : 0 ≤ c) :
    c / 4 ≤ cornerBase (G.pointAcross q') - cornerBase (G.pointAcross q) := by
  have hhi : G.pointAcross q' ∈ Ioo (-(7 / 4) : ℝ) (-(5 / 4)) ∨ -(3 / 4) ≤ G.pointAcross q' := by
    rcases cornerBase_pointAcross_cases (G := G) hq' with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inl h'
    · exact Or.inr h'
  linarith [quarter_le_cornerBase_sub (X := G.pointAcross q) (by linarith) hhi]

/-- A point of a leg has its slot near the leg, on the left seen from the tail. -/
theorem legSlot_mem {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = false) :
    |G.legSlot L q - legPosition Γ G.base q.1| ∈ Ioo (1 / 32 : ℝ) (3 / 16) := by
  have h := abs_lt.1 (G.abs_pointAcross_sub_lt hq)
  simp only [legSlot]
  split_ifs <;> constructor <;>
    first
    | (rw [abs_lt]; constructor <;> linarith)
    | (rw [lt_abs]; first | (left; linarith) | (right; linarith))

/-- Two different legs of a vertex are at least one apart. -/
theorem one_le_abs_legPosition_sub {d d' : D} (hΓ : Γ.IsTrivalent) (hv : Γ.vert d = Γ.vert d')
    (hne : d ≠ d') : 1 ≤ |legPosition Γ G.base d - legPosition Γ G.base d'| := by
  rcases legPosition_cases (Γ := Γ) G.base d with e | e | e <;>
    rcases legPosition_cases (Γ := Γ) G.base d' with e' | e' | e' <;>
    first
    | exact absurd (legPosition_injective hΓ G.vert_base hv (e.trans e'.symm)) hne
    | (rw [e, e']; norm_num)

/-- In one sheet of a vertex the slots keep the order of the places. -/
theorem slotEnd_lt_slotEnd {q q' : Γ.SidePoint L.mid L.corner} (hv : Γ.vert q'.1 = Γ.vert q.1)
    (hs : q'.2.2.1 = q.2.2.1) (h : G.pointAcross q < G.pointAcross q') :
    G.slotEnd L q < G.slotEnd L q' := by
  obtain ⟨hg, hg', hsep, hcor, -⟩ := G.collarGap_spec L
  have hgap : G.collarGap L ≤ G.pointAcross q' - G.pointAcross q := by
    have := hsep q' q hv.symm hs.symm fun e => by simp [e] at h
    rwa [abs_of_pos (sub_pos.2 h)] at this
  have htilt : ∀ x : Γ.SidePoint L.mid L.corner,
      |G.cornerTilt L x * (sheetSign x / 2)| ≤ G.collarGap L / 32 := fun x =>
    abs_cornerTilt_mul_le x (by rcases sheetSign_cases x with e | e <;> norm_num [e])
  have hleg : ∀ x : Γ.SidePoint L.mid L.corner, x.2.1 = false →
      |G.pointAcross x - legPosition Γ G.base x.1| < 1 / 8 := fun x hx =>
    G.abs_pointAcross_sub_lt hx
  have hcl : ∀ {c l : Γ.SidePoint L.mid L.corner}, c.2.1 = true → l.2.1 = false →
      Γ.vert l.1 = Γ.vert c.1 → (G.pointAcross c < G.pointAcross l →
        G.slotEnd L c < G.slotEnd L l) ∧
      (G.pointAcross l < G.pointAcross c → G.slotEnd L l < G.slotEnd L c) := by
    intro c l hc hl hv
    have hd := hcor c l.1 hc hv
    have hl' := abs_lt.1 (hleg l hl)
    have hls := abs_lt.1 (legSlot_mem (G := G) hl).2
    have ht := abs_le.1 (htilt c)
    simp only [slotEnd, hc, hl, cornerSlot, if_true, Bool.false_eq_true, if_false]
    constructor <;> intro hlt
    · rw [abs_of_neg (by
        by_contra h0; push Not at h0; rw [abs_of_nonneg h0] at hd; linarith)] at hd
      rcases cornerBase_pointAcross_cases (G := G) hc with ⟨-, hb⟩ | ⟨-, -, hb⟩
      · have hL := (legPosition_mem (Γ := Γ) G.base l.1).1
        linarith [hb.2]
      · rw [hb]; linarith
    · rw [abs_of_pos (by
        by_contra h0; push Not at h0; rw [abs_of_nonpos h0] at hd; linarith)] at hd
      rcases cornerBase_pointAcross_cases (G := G) hc with ⟨hb', -⟩ | ⟨-, -, hb⟩
      · have hL := (legPosition_mem (Γ := Γ) G.base l.1).1
        linarith [hb'.2]
      · rw [hb]; linarith
  rcases Bool.eq_false_or_eq_true q.2.1 with hq | hq <;>
    rcases Bool.eq_false_or_eq_true q'.2.1 with hq' | hq'
  · have := cornerBase_pointAcross_lt (G := G) (q := q) hq' hgap hg.le
    simp only [slotEnd, hq, hq', cornerSlot, if_true]
    linarith [abs_le.1 (htilt q), abs_le.1 (htilt q')]
  · exact (hcl hq hq' hv).1 h
  · exact (hcl hq' hq hv.symm).2 h
  · simp only [slotEnd, hq, hq', Bool.false_eq_true, if_false]
    by_cases hd : q'.1 = q.1
    · simp only [legSlot, hd, hs]
      linarith
    · have := one_le_abs_legPosition_sub (G := G) L.trivalent hv hd
      have a := abs_lt.1 (hleg q hq)
      have b := abs_lt.1 (hleg q' hq')
      have a' := abs_lt.1 (legSlot_mem (G := G) hq).2
      have b' := abs_lt.1 (legSlot_mem (G := G) hq').2
      rcases le_abs'.1 this with h' | h' <;> linarith

/-- Different points of a vertex have different slots. -/
theorem slotEnd_injective {q q' : Γ.SidePoint L.mid L.corner} (hv : Γ.vert q'.1 = Γ.vert q.1)
    (h : G.slotEnd L q = G.slotEnd L q') : q = q' := by
  by_cases hs : q'.2.2.1 = q.2.2.1
  · rcases lt_trichotomy (G.pointAcross q) (G.pointAcross q') with h' | h' | h'
    · exact absurd h (slotEnd_lt_slotEnd hv hs h').ne
    · exact G.pointAcross_injective L.trivalent hv hs h'
    · exact absurd h (slotEnd_lt_slotEnd hv.symm hs.symm h').ne'
  exfalso
  obtain ⟨hg, hg', hsep, hcor, -⟩ := G.collarGap_spec L
  have hsign : sheetSign q' = -sheetSign q := by
    simp only [sheetSign]
    revert hs
    cases q.2.2.1 <;> cases q'.2.2.1 <;> simp
  have htilt : ∀ x : Γ.SidePoint L.mid L.corner,
      |G.cornerTilt L x * (sheetSign x / 2)| ≤ G.collarGap L / 32 := fun x =>
    abs_cornerTilt_mul_le x (by rcases sheetSign_cases x with e | e <;> norm_num [e])
  have hcl : ∀ {c l : Γ.SidePoint L.mid L.corner}, c.2.1 = true → l.2.1 = false →
      Γ.vert l.1 = Γ.vert c.1 → G.slotEnd L c ≠ G.slotEnd L l := by
    intro c l hc hl hv h
    simp only [slotEnd, hc, hl, cornerSlot, if_true, Bool.false_eq_true, if_false] at h
    have hls := abs_lt.1 (legSlot_mem (G := G) hl).2
    have ht := abs_le.1 (htilt c)
    rcases cornerBase_pointAcross_cases (G := G) hc with ⟨-, hb⟩ | ⟨-, -, hb⟩
    · linarith [hb.2, (legPosition_mem (Γ := Γ) G.base l.1).1]
    · rw [hb] at h
      rcases le_abs'.1 (hcor c l.1 hc hv) with h' | h' <;> linarith
  rcases Bool.eq_false_or_eq_true q.2.1 with hq | hq <;>
    rcases Bool.eq_false_or_eq_true q'.2.1 with hq' | hq'
  · obtain ⟨hj, hjc, hjs⟩ := joinPoint_corner hq
    have hjs' : q'.2.2.1 = (joinPoint q).2.2.1 := by
      rw [hjs]; revert hs; cases q.2.2.1 <;> cases q'.2.2.1 <;> simp
    by_cases he : q' = joinPoint q
    · have h2 : G.cornerSlot L q (sheetSign q / 2) = G.cornerSlot L q (-sheetSign q / 2) := by
        have := h
        simp only [slotEnd, hq, hq', if_true] at this
        rw [this, hsign, he, cornerSlot_joinPoint hq]
      simp only [cornerSlot, cornerTilt] at h2
      cases he : isExit L q <;> rw [he] at h2 <;> rcases sheetSign_cases q with e | e <;>
        rw [e] at h2 <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, one_div,
          add_right_inj, mul_eq_mul_left_iff, div_eq_zero_iff, neg_eq_zero, OfNat.ofNat_ne_zero,
          or_false, neg_neg] at h2 <;> rcases h2 with h2 | h2 <;> linarith
    · have hgap := hsep (joinPoint q) q' (by rw [hj, hv]) hjs' (Ne.symm he)
      rw [G.pointAcross_joinPoint_corner hq] at hgap
      simp only [slotEnd, hq, hq', cornerSlot, if_true] at h
      rcases le_abs'.1 hgap with h' | h'
      · linarith [cornerBase_pointAcross_lt (G := G) (q := q) hq'
          (c := G.collarGap L) (by linarith) hg.le, abs_le.1 (htilt q), abs_le.1 (htilt q')]
      · linarith [cornerBase_pointAcross_lt (G := G) (q := q') hq
          (c := G.collarGap L) h' hg.le, abs_le.1 (htilt q), abs_le.1 (htilt q')]
  · exact hcl hq hq' hv h
  · exact hcl hq' hq hv.symm h.symm
  · simp only [slotEnd, hq, hq', Bool.false_eq_true, if_false] at h
    by_cases hd : q'.1 = q.1
    · simp only [legSlot, hd] at h
      have a := abs_lt.1 (G.abs_pointAcross_sub_lt hq)
      have b := abs_lt.1 (G.abs_pointAcross_sub_lt hq')
      rw [hd] at b
      revert h hs
      cases q.2.2.1 <;> cases q'.2.2.1 <;> simp only [not_true_eq_false, Bool.false_eq_true,
        ↓reduceIte, ite_mul, neg_mul, one_mul, add_right_inj, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, div_left_inj', sub_left_inj, imp_false, IsEmpty.forall_iff,
        Bool.true_eq_false, one_div, forall_const] <;> split_ifs <;> intro h <;> linarith
    · have := one_le_abs_legPosition_sub (G := G) L.trivalent hv hd
      have a := abs_lt.1 (legSlot_mem (G := G) hq).2
      have b := abs_lt.1 (legSlot_mem (G := G) hq').2
      rcases le_abs'.1 this with h' | h' <;> linarith

/-- No slot is the place of a ribbon at its vertex. -/
theorem slotEnd_ne_legPosition (q : Γ.SidePoint L.mid L.corner) {d : D}
    (hv : Γ.vert d = Γ.vert q.1) : G.slotEnd L q ≠ legPosition Γ G.base d := by
  obtain ⟨hg, -, -, hcor, -⟩ := G.collarGap_spec L
  rcases Bool.eq_false_or_eq_true q.2.1 with hq | hq
  · intro h
    have ht := abs_le.1 (abs_cornerTilt_mul_le (G := G) q (z := sheetSign q / 2)
      (by rcases sheetSign_cases q with e | e <;> norm_num [e]))
    simp only [slotEnd, hq, cornerSlot, if_true] at h
    rcases cornerBase_pointAcross_cases (G := G) hq with ⟨-, hb⟩ | ⟨-, -, hb⟩
    · linarith [hb.2, (legPosition_mem (Γ := Γ) G.base d).1, (G.collarGap_spec L).2.1]
    · rw [hb] at h
      rcases le_abs'.1 (hcor q d hq hv) with h' | h' <;> linarith
  · intro h
    simp only [slotEnd, hq, Bool.false_eq_true, if_false] at h
    have a := legSlot_mem (G := G) hq
    rw [h] at a
    by_cases hd : d = q.1
    · simp [hd] at a; norm_num at a
    · linarith [one_le_abs_legPosition_sub (G := G) L.trivalent hv hd, a.2]

/-- The slots lie in the core of the vertex. -/
theorem slotEnd_mem (q : Γ.SidePoint L.mid L.corner) :
    G.slotEnd L q ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) := by
  rcases Bool.eq_false_or_eq_true q.2.1 with hq | hq
  · have ht := abs_le.1 (abs_cornerTilt_mul_le (G := G) q (z := sheetSign q / 2)
      (by rcases sheetSign_cases q with e | e <;> norm_num [e]))
    simp only [slotEnd, hq, cornerSlot, if_true]
    have := (G.collarGap_spec L).2.1
    rcases cornerBase_pointAcross_cases (G := G) hq with ⟨-, hb⟩ | ⟨h₁, h₂, hb⟩
    · constructor <;> linarith [hb.1, hb.2]
    · rw [hb]; constructor <;> linarith
  · simp only [slotEnd, hq, Bool.false_eq_true, if_false]
    have a := abs_lt.1 (legSlot_mem (G := G) hq).2
    constructor <;> linarith [(legPosition_mem (Γ := Γ) G.base q.1).1,
      (legPosition_mem (Γ := Γ) G.base q.1).2]

end ThickGraph

end LatticeConjectures.Skein
