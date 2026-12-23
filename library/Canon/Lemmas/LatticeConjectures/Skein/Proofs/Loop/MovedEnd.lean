/-
The end of the move of a loop beside a state.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveCoords
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateShape
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Band

/-!
# The end of the move

At the end of the move the ends of the chords are lanes over the body of their vertex. Below the
crossing a lane is the vertical over its place in the body at the height zero across the sheets,
above the crossing the vertical over its slot. The rolls lie flat in the plane of the vertex, the
lanes along an edge are straight at their distance from its middle, and all framings point to the
top sheet.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.endLane`: the lane of an end of a chord.
* `LatticeConjectures.Skein.ThickGraph.laneU`: the distance of a lane from the middle of its edge.

## Main results

* `LatticeConjectures.Skein.ThickGraph.chordMove_one_of_le`,
  `LatticeConjectures.Skein.ThickGraph.chordMove_one_of_ge`: the ends of a chord are lanes.
* `LatticeConjectures.Skein.ThickGraph.chordMove_one_of_low`: low parts of chords lie flat.
* `LatticeConjectures.Skein.ThickGraph.vertexMap_legSlot`: a lane over a leg runs along the edge.
* `LatticeConjectures.Skein.ThickGraph.movedLoop_one_mem`: the moved loop lies in the core.
-/

open CombinatorialMapB Set RibbonGraphB Real
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The height in the chart of a vertex of a chord at a time off its middle part. -/
def legHeight (w : ℝ) : ℝ :=
  1 + squash (w ^ 2 - 2)

/-- Where the height of an end of a chord lies. -/
theorem legHeight_mem (w : ℝ) : legHeight w ∈ Ioo (0 : ℝ) 2 := by
  have := squash_mem_Ioo (w ^ 2 - 2)
  constructor <;> simp only [legHeight] <;> linarith [this.1, this.2]

/-- The time along an edge of a lane at the height `Y` over the leg of a dart. -/
def legTime (tail : Prop) [Decidable tail] (Y : ℝ) : ℝ :=
  if tail then (Y - 1) / 4 else 1 - (Y - 1) / 4

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The place across of the lane to the point `q` at the height `Y`. -/
def laneX (q : Γ.SidePoint L.mid L.corner) (Y : ℝ) : ℝ :=
  bodySlot q.2.2.1 (G.pointAcross q) +
    crossShare Y * (G.slotEnd L q - bodySlot q.2.2.1 (G.pointAcross q))

/-- The lane to the point `q` at the height `Y`, at the end of the move. -/
def endLane (q : Γ.SidePoint L.mid L.corner) (Y : ℝ) : ℝ × ℝ × ℝ :=
  (G.laneX L q Y, liftEnd L q Y, sheetSign q / 2 * (1 - flattening Y))

/-- The distance of the lane of a point of a leg from the middle of the edge, to its left. -/
def laneU (q : Γ.SidePoint L.mid L.corner) : ℝ :=
  G.bandFactor L q * (G.legSlot L q - legPosition Γ G.base q.1)

variable {G L}

/-- At the end before its middle a chord is the lane to its entry. -/
theorem chordMove_one_of_le (x : Γ.SidePoint L.mid L.corner) {w : ℝ} (hw : w ≤ -1) :
    G.chordMove L 1 x w = G.endLane L x (legHeight w) := by
  have hp : G.chordCoord L x (w, 1 / 2, 0) =
      (G.pointAcross x, legHeight w, sheetSign x / 2) := by
    simp only [chordCoord, arch_of_le hw, chordMiddle, chordRadius, legHeight]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> ring
  simp only [chordMove, hp, endLane, laneX, chordSlot, chordLift, endShare_eq.1 hw]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- At the end after its middle a chord is the lane to its exit. -/
theorem chordMove_one_of_ge (x : Γ.SidePoint L.mid L.corner) {w : ℝ} (hw : 1 ≤ w) :
    G.chordMove L 1 x w = G.endLane L (L.chord x) (legHeight w) := by
  have hs : sheetSign (L.chord x) = sheetSign x := by simp only [sheetSign, L.chord_sheet]
  have hp : G.chordCoord L x (w, 1 / 2, 0) =
      (G.pointAcross (L.chord x), legHeight w, sheetSign x / 2) := by
    simp only [chordCoord, arch_of_ge hw, chordMiddle, chordRadius, legHeight]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> ring
  simp only [chordMove, hp, endLane, laneX, chordSlot, chordLift, endShare_eq.2 hw, L.chord_sheet,
    hs]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- Below the crossing a chord lies flat over its places in the body. -/
theorem chordMove_one_of_low (x : Γ.SidePoint L.mid L.corner) {w : ℝ}
    (hY : (G.chordCoord L x (w, 1 / 2, 0)).2.1 ≤ 13 / 16) :
    G.chordMove L 1 x w = (bodySlot x.2.2.1 (G.chordCoord L x (w, 1 / 2, 0)).1,
      (G.chordCoord L x (w, 1 / 2, 0)).2.1, 0) := by
  set p := G.chordCoord L x (w, 1 / 2, 0)
  have hl : ∀ q, liftEnd L q p.2.1 = p.2.1 := fun q => by
    rw [liftEnd, loweredHeight_of_le (by linarith), ite_self]
  simp only [chordMove, chordSlot, chordLift]
  rw [hl, hl, crossShare_of_le (by linarith), flattening_eq_one (Or.inl hY)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- A lane above the crossing. -/
theorem endLane_of_high (q : Γ.SidePoint L.mid L.corner) {Y : ℝ} (hY : 15 / 16 ≤ Y) :
    G.endLane L q Y = (G.slotEnd L q, liftEnd L q Y, 0) := by
  simp [endLane, laneX, crossShare_of_ge (show 29 / 32 ≤ Y by linarith),
    flattening_eq_one (Or.inr hY)]

/-- A lane to a point of a leg above the crossing. -/
theorem endLane_of_mid {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = false) {Y : ℝ}
    (hY : 15 / 16 ≤ Y) : G.endLane L q Y = (G.legSlot L q, Y, 0) := by
  simp [endLane_of_high q hY, slotEnd, liftEnd, hq]

/-- A roll lies flat at the end. -/
theorem rollMove_one (y : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.rollMove L 1 y w = (G.cornerSlot L y (G.cornerCoord L y (w, 1 / 2, 0)).2.2,
      loweredHeight (G.cornerCoord L y (w, 1 / 2, 0)).2.1, 0) := by
  simp [rollMove]

/-- The piece along an edge is straight at the end. -/
theorem bandMove_one (y : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.bandMove L 1 y w = ((G.edgeCoord L y (w, 1 / 2, 0)).1, G.laneU L y, 0) := by
  simp [bandMove, laneU]

/-- At the end the framings point to the top sheet. -/
theorem turn_one (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.chordTurn L 1 x w = (0, 0, 1) ∧ G.rollTurn L 1 x = (0, 0, 1) ∧
      G.bandTurn L 1 x = (0, 0, 1) := by
  simp [chordTurn, rollTurn, bandTurn]

/-- The lane of a point of a leg is left of the middle of the edge, the bottom sheet outside. -/
theorem laneU_mem {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = false) :
    G.laneU L q ∈ if q.2.2.1 then Ioo (1 / 8 : ℝ) (3 / 8) else Ioo (1 / 2 : ℝ) (3 / 4) := by
  have h := abs_lt.1 (G.abs_pointAcross_sub_lt hq)
  simp only [laneU, bandFactor, legSlot]
  cases q.2.2.1 <;> split_ifs <;> simp_all <;> constructor <;> linarith

/-- The lanes of legs lie in the open half to the left of the middle of the cross section. -/
theorem laneU_mem_Ioo {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = false) :
    G.laneU L q ∈ Ioo (1 / 8 : ℝ) (3 / 4) := by
  have h := laneU_mem (G := G) hq
  split_ifs at h <;> constructor <;> linarith [h.1, h.2]

/-- The two ends of a lane along an edge are at one distance from the middle. -/
theorem laneU_joinPoint {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = false) :
    G.laneU L (joinPoint q) = G.laneU L q := by
  obtain ⟨hd, -, hs⟩ := joinPoint_mid hq
  have hp := G.pointAcross_joinPoint_mid hq
  have he : Γ.edge (Γ.flip q.1) = Γ.edge q.1 := Γ.edge_flip_apply q.1
  simp only [laneU, bandFactor, legSlot, hd, hs, he]
  by_cases ht : G.tail (Γ.edge q.1) = q.1
  · have : G.tail (Γ.edge q.1) ≠ Γ.flip q.1 := fun h => Γ.flip_ne q.1 (h.symm.trans ht)
    rw [if_pos ht, if_pos ht, if_neg this, if_neg this]
    linarith
  · have ht' : G.tail (Γ.edge q.1) = Γ.flip q.1 := by
      have := flip_tail_of_ne G ht
      rw [← this, Γ.flip_flip, this]
    rw [if_neg ht, if_neg ht, if_pos ht', if_pos ht']
    linarith

/-- Lanes of different points at one end of an edge are apart. -/
theorem laneU_inj {q q' : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = false) (hq' : q'.2.1 = false)
    (hd : q'.1 = q.1) (h : G.laneU L q = G.laneU L q') : q = q' := by
  have hne : G.bandFactor L q ≠ 0 := by
    simp only [bandFactor]; split_ifs <;> norm_num
  have hf : G.bandFactor L q' = G.bandFactor L q := by simp only [bandFactor, hd]
  simp only [laneU, hf, hd] at h
  refine slotEnd_injective (G := G) (by rw [hd]) ?_
  simp only [slotEnd, hq, hq', Bool.false_eq_true, if_false]
  linarith [mul_left_cancel₀ hne h]

open Classical in
/-- A lane over a leg runs along the edge, with the same direction across the sheets. -/
theorem vertexMap_legSlot {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = false) {Y : ℝ}
    (hY : Y ∈ Ioo (1 : ℝ) 2) :
    ((legTime (G.tail (Γ.edge q.1) = q.1) Y, G.laneU L q, 0) : ℝ × ℝ × ℝ) ∈ bandDom ∧
    G.vertexMap (Γ.vert q.1) (G.legSlot L q, Y, 0) =
        G.bandMap (Γ.edge q.1) (legTime (G.tail (Γ.edge q.1) = q.1) Y, G.laneU L q, 0) ∧
      fderiv ℝ (G.vertexMap (Γ.vert q.1)) (G.legSlot L q, Y, 0) (0, 0, 1) =
        fderiv ℝ (G.bandMap (Γ.edge q.1))
          (legTime (G.tail (Γ.edge q.1) = q.1) Y, G.laneU L q, 0) (0, 0, 1) := by
  have hu := laneU_mem_Ioo (G := G) hq
  have hu' : G.laneU L q ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdom : legTime (G.tail (Γ.edge q.1) = q.1) Y ∈ Ioo (0 : ℝ) 1 := by
    simp only [legTime]; split_ifs <;> constructor <;> linarith [hY.1, hY.2]
  refine ⟨⟨hdom, hu', by norm_num⟩, ?_⟩
  by_cases ht : G.tail (Γ.edge q.1) = q.1
  · have hb := G.band_start_frame (Γ.edge q.1) hu' (t := (Y - 1) / 4)
      ⟨by linarith [hY.1], by linarith [hY.2]⟩
    have e : legPosition Γ G.base q.1 - G.laneU L q / 4 = G.legSlot L q := by
      simp only [laneU, bandFactor, if_pos ht]; ring
    rw [ht, e, show 1 + 4 * ((Y - 1) / 4) = Y by ring] at hb
    simp only [legTime, if_pos ht]
    exact ⟨hb.1.symm, hb.2.symm⟩
  · have he : Γ.flip (G.tail (Γ.edge q.1)) = q.1 := flip_tail_of_ne G ht
    have hb := G.band_end_frame (Γ.edge q.1) hu' (t := 1 - (Y - 1) / 4)
      ⟨by linarith [hY.2], by linarith [hY.1]⟩
    have e : legPosition Γ G.base q.1 + G.laneU L q / 4 = G.legSlot L q := by
      simp only [laneU, bandFactor, if_neg ht]; ring
    rw [he, e, show 1 + 4 * (1 - (1 - (Y - 1) / 4)) = Y by ring] at hb
    simp only [legTime, if_neg ht]
    exact ⟨hb.1.symm, hb.2.symm⟩

variable (G L) in
/-- The points of a chord at the end: flat in the body, or on the lanes of its ends. -/
theorem chordMove_one_cases (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    (∃ X ∈ Ioo (-2 : ℝ) 2, ∃ Y ∈ Ioo (0 : ℝ) (1 / 2),
      G.chordMove L 1 x w = (bodySlot x.2.2.1 X, Y, 0)) ∨
    ∃ q : Γ.SidePoint L.mid L.corner, (q = x ∧ w ≤ -1 ∨ q = L.chord x ∧ 1 ≤ w) ∧
      Γ.vert q.1 = Γ.vert x.1 ∧ G.chordMove L 1 x w = G.endLane L q (legHeight w) := by
  rcases le_or_gt w (-1) with h₁ | h₁
  · exact Or.inr ⟨x, Or.inl ⟨rfl, h₁⟩, rfl, chordMove_one_of_le x h₁⟩
  rcases le_or_gt 1 w with h₂ | h₂
  · exact Or.inr ⟨L.chord x, Or.inr ⟨rfl, h₂⟩, L.chord_vert x, chordMove_one_of_ge x h₂⟩
  have hY := chordCoord_snd_lt_half (G := G) x (r := 1 / 2) (t := 0) (by norm_num) ⟨h₁, h₂⟩
  have hm := chordCoord_mem (G := G) x (q := (w, 1 / 2, 0)) (by norm_num) (by norm_num)
  refine Or.inl ⟨_, hm.1, (G.chordCoord L x (w, 1 / 2, 0)).2.1, ⟨?_, hY⟩,
    chordMove_one_of_low x (hY.le.trans (by norm_num))⟩
  simp only [chordCoord]
  linarith [(squash_mem_Ioo (arch (G.chordMiddle L x) (G.chordRadius L x 0)
    (G.chordSlope L x) w).2).1]

/-- A lane stays in the core across. -/
theorem laneX_mem (q : Γ.SidePoint L.mid L.corner) (Y : ℝ) :
    G.laneX L q Y ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) :=
  blend_mem_Ioo ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    (bodySlot_mem_chart _ ⟨by linarith [(G.pointAcross_mem q).1],
      by linarith [(G.pointAcross_mem q).2]⟩) (G.slotEnd_mem q)

/-- A lane stays in the core across the sheets. -/
theorem abs_endLane_depth_le (q : Γ.SidePoint L.mid L.corner) (Y : ℝ) :
    |(G.endLane L q Y).2.2| ≤ 1 / 16 := by
  have h := flattening_mem Y
  rw [endLane, abs_le]
  rcases sheetSign_cases q with e | e <;> simp only [e] <;> constructor <;> linarith [h.1, h.2]

/-- A point of the slot of a corner lies in the core across. -/
theorem cornerSlot_mem_core {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) {z : ℝ}
    (hz : |z| ≤ 1) : G.cornerSlot L y z ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) := by
  have h := abs_cornerTilt_mul_le (G := G) y (z := z / 2) (by rw [abs_div, abs_two]; linarith)
  rw [← mul_div_assoc, abs_div, abs_two] at h
  obtain ⟨h₁, h₂⟩ := abs_le.1 (show |G.cornerTilt L y * z| ≤ G.collarGap L / 16 by linarith)
  have hg := (G.collarGap_spec L).2.1
  simp only [cornerSlot]
  rcases cornerBase_pointAcross_cases (G := G) hy with ⟨-, hc⟩ | ⟨hc₁, hc₂, hc⟩
  · constructor <;> linarith [hc.1, hc.2]
  · rw [hc]; constructor <;> linarith

/-- The time along an edge of its middle piece. -/
theorem bandTime_mem {w : ℝ} (hw : w ∈ Icc (2 : ℝ) (21 / 10)) :
    bandTime w ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
  have hwin : ∀ v ∈ Icc (2 : ℝ) (21 / 10), v ∈ window := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have h2 : (1 / 2 : ℝ) ≤ squash 2 := by
    have := strictMono_squash.monotone (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [show squash 1 = 1 / 2 by rw [squash, arctan_one]; field_simp; norm_num] at this
  have lo := strictMonoOn_bandTime.monotoneOn (hwin 2 (by norm_num)) (hwin w hw) hw.1
  have hi := strictMonoOn_bandTime.monotoneOn (hwin w hw) (hwin _ (by norm_num)) hw.2
  rw [bandTime_of_le (by norm_num), show ((2 : ℝ) ^ 2 - 2) = 2 by norm_num] at lo
  rw [bandTime_of_ge (w := 21 / 10) (by norm_num),
    show ((41 / 10 - 21 / 10 : ℝ) ^ 2 - 2) = 2 by norm_num] at hi
  constructor <;> linarith

/-- **The moved loop lies in the core**: in the pieces of the vertices below `9 / 8` and in the
middle parts of the edges. -/
theorem movedLoop_one_mem (p : P) (θ : ℝ) :
    G.movedLoop L p 1 θ ∈ (⋃ v, G.vertexMap v '' (vertexCoreDom ∩ {p | p.2.1 < 9 / 8})) ∪
      ⋃ e, G.bandMap e '' (Icc (1 / 32 : ℝ) (31 / 32) ×ˢ crossSection) := by
  have hz : ∀ z : ℝ, z = 0 → z ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := fun z hz => by
    rw [hz]; norm_num
  have hv : ∀ v {x y z : ℝ}, x ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) → y ∈ Ioo (-(1 / 2) : ℝ) (9 / 8) →
      z ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → G.vertexMap v (x, y, z) ∈
        (⋃ v, G.vertexMap v '' (vertexCoreDom ∩ {p | p.2.1 < 9 / 8})) ∪
          ⋃ e, G.bandMap e '' (Icc (1 / 32 : ℝ) (31 / 32) ×ˢ crossSection) :=
    fun v x y z hx hy hz => Or.inl (mem_iUnion.2
      ⟨v, (x, y, z), ⟨⟨hx, ⟨hy.1, by linarith [hy.2]⟩, hz⟩, hy.2⟩, rfl⟩)
  simp only [movedLoop]
  split_ifs with h₁ h₂
  · set x := loopPoint L p (loopIndex θ)
    set w := loopOffset θ
    rcases G.chordMove_one_cases L x w with ⟨X, hX, Y, hY, e⟩ | ⟨q, -, hvq, e⟩
    · rw [e]
      exact hv _ (bodySlot_mem_chart _ hX) ⟨by linarith [hY.1], by linarith [hY.2]⟩ (hz 0 rfl)
    rw [e, ← hvq]
    have hd : -(1 / 16) ≤ sheetSign q / 2 * (1 - flattening (legHeight w)) ∧
        sheetSign q / 2 * (1 - flattening (legHeight w)) ≤ 1 / 16 :=
      abs_le.1 (abs_endLane_depth_le (G := G) q (legHeight w))
    have hY := legHeight_mem w
    rcases lt_or_ge (G.endLane L q (legHeight w)).2.1 (9 / 8) with hlt | hge
    · refine hv _ (x := G.laneX L q (legHeight w)) (laneX_mem q _) ⟨?_, hlt⟩
        ⟨by linarith [hd.1], by linarith [hd.2]⟩
      change -(1 / 2) < liftEnd L q (legHeight w)
      unfold liftEnd
      split_ifs
      · have := strictMono_loweredHeight (show -(1 / 2) < legHeight w by linarith [hY.1])
        rwa [loweredHeight_of_le (by norm_num)] at this
      · linarith [hY.1]
    · have hmid : q.2.1 = false := by
        by_contra hc
        simp only [Bool.not_eq_false] at hc
        simp only [endLane, liftEnd, hc, if_true] at hge
        linarith [(loweredHeight_mem ⟨by linarith [hY.1], hY.2⟩).2]
      have hge' : 9 / 8 ≤ legHeight w := by simpa [endLane, liftEnd, hmid] using hge
      rw [endLane_of_mid hmid (by linarith)]
      obtain ⟨-, e', -⟩ := vertexMap_legSlot (G := G) hmid (Y := legHeight w)
        ⟨by linarith, hY.2⟩
      have hu := laneU_mem_Ioo (G := G) hmid
      refine Or.inr (mem_iUnion.2 ⟨_, _, ⟨?_, ⟨⟨by linarith [hu.1], hu.2⟩, hz 0 rfl⟩⟩, e'.symm⟩)
      simp only [legTime]
      split_ifs <;> constructor <;> linarith [hY.2]
  · rw [rollMove_one]
    have hm := cornerCoord_mem (G := G) (L.chord (loopPoint L p (loopIndex θ)))
      (q := (loopOffset θ, 1 / 2, 0)) (by norm_num)
    exact hv _ (cornerSlot_mem_core h₂ (abs_le.2 ⟨hm.2.2.1.le, hm.2.2.2.le⟩))
      ⟨by
        have := strictMono_loweredHeight (show -(1 / 2) <
          (G.cornerCoord L (L.chord (loopPoint L p (loopIndex θ))) (loopOffset θ, 1 / 2, 0)).2.1 by
            simp only [cornerCoord]
            linarith [(squash_mem_Ioo (roll (height (1 / 2)) (rollTime (loopOffset θ))).1).1,
              (squash_mem_Ioo (roll (height (1 / 2)) (rollTime (loopOffset θ))).1).2])
        rwa [loweredHeight_of_le (by norm_num)] at this,
      by linarith [(loweredHeight_mem hm.2.1).2]⟩ (hz 0 rfl)
  · simp only [Bool.not_eq_true] at h₂
    rw [bandMove_one]
    have hb := bandTime_mem (w := loopOffset θ) ⟨not_lt.1 h₁, (loopOffset_mem θ).2.le⟩
    have hu := laneU_mem_Ioo (G := G) h₂
    refine Or.inr (mem_iUnion.2 ⟨_, _, ⟨?_, ⟨⟨by linarith [hu.1], hu.2⟩, hz 0 rfl⟩⟩, rfl⟩)
    simp only [edgeCoord]
    split_ifs <;> constructor <;> linarith [hb.1, hb.2]

end ThickGraph

end LatticeConjectures.Skein
