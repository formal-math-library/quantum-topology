/-
A loop on the collar moved beside a state, in the coordinates of the charts.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.Slots
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarLoop

/-!
# A loop moved beside a state

At the stage `s` every point of the loop of height `1 / 2` has gone the share `s` of the straight
way to its final place. In the body of a vertex the final place is a slot of its sheet, the
lanes cross between the heights `27 / 32` and `29 / 32`, where alone they keep an eighth of their
height across the sheets, and above they stand in the slots of their ends; the corners are lowered
below the height `17 / 16`. The framing goes in the same way from across the collar, turned round,
to the top sheet.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.chordMove`, `LatticeConjectures.Skein.ThickGraph.rollMove`,
  `LatticeConjectures.Skein.ThickGraph.bandMove`: the pieces at a stage.
* `LatticeConjectures.Skein.ThickGraph.chordTurn`, `LatticeConjectures.Skein.ThickGraph.rollTurn`,
  `LatticeConjectures.Skein.ThickGraph.bandTurn`: their framings.
* `LatticeConjectures.Skein.ThickGraph.movedLoop`,
  `LatticeConjectures.Skein.ThickGraph.movedFraming`: the loop of a plaquette at a stage.

## Main results

* `LatticeConjectures.Skein.ThickGraph.movedLoop_zero`: it starts on the collar.
* `LatticeConjectures.Skein.ThickGraph.chordMove_mem`,
  `LatticeConjectures.Skein.ThickGraph.rollMove_mem`,
  `LatticeConjectures.Skein.ThickGraph.bandMove_mem`: the pieces stay in their charts.
-/

open CombinatorialMapB Set RibbonGraphB Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The share of the crossing of the lanes at a height. -/
def crossShare (Y : ℝ) : ℝ :=
  smoothTransition ((Y - 27 / 32) * 16)

/-- The share of the height across the sheets that is given up at a height: all of it, but in
the crossing seven eighths. -/
def flattening (Y : ℝ) : ℝ :=
  1 - 1 / 8 * (smoothTransition ((Y - 13 / 16) * 32) * smoothTransition ((15 / 16 - Y) * 32))

/-- The share of the crossing is smooth. -/
theorem contDiff_crossShare : ContDiff ℝ ∞ crossShare :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

/-- The share given up across the sheets is smooth. -/
theorem contDiff_flattening : ContDiff ℝ ∞ flattening :=
  contDiff_const.sub (contDiff_const.mul
    ((smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const))))

/-- The heights of the corners lowered below `17 / 16`. -/
def loweredHeight (Y : ℝ) : ℝ :=
  Y + smoothTransition ((Y - 31 / 32) * 32) * (1 + (Y - 1) / 16 - Y)

/-- The share of the end of a chord at a time. -/
def endShare (w : ℝ) : ℝ :=
  turning w / π

/-- The factor of the coordinate across at a stage in the body. -/
def bodyFactor (s : ℝ) : ℝ :=
  1 - 63 / 64 * s

/-- Below the crossing no share is given. -/
theorem crossShare_of_le {Y : ℝ} (hY : Y ≤ 27 / 32) : crossShare Y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- Above the crossing all is given. -/
theorem crossShare_of_ge {Y : ℝ} (hY : 29 / 32 ≤ Y) : crossShare Y = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- Away from the crossing the height across is given up. -/
theorem flattening_eq_one {Y : ℝ} (hY : Y ≤ 13 / 16 ∨ 15 / 16 ≤ Y) : flattening Y = 1 := by
  rcases hY with h | h
  · rw [flattening, smoothTransition.zero_of_nonpos (x := (Y - 13 / 16) * 32) (by linarith)]
    ring
  · rw [flattening, smoothTransition.zero_of_nonpos (x := (15 / 16 - Y) * 32) (by linarith)]
    ring

/-- In the crossing an eighth of the height across is kept. -/
theorem flattening_of_mem {Y : ℝ} (hY : Y ∈ Icc (27 / 32 : ℝ) (29 / 32)) :
    flattening Y = 7 / 8 := by
  rw [flattening, smoothTransition.one_of_one_le (by linarith [hY.1]),
    smoothTransition.one_of_one_le (by linarith [hY.2])]
  ring

/-- At every height at least seven eighths of the height across are given up. -/
theorem flattening_mem (Y : ℝ) : flattening Y ∈ Icc (7 / 8 : ℝ) 1 := by
  have h₁ := smoothTransition.nonneg ((Y - 13 / 16) * 32)
  have h₂ := smoothTransition.le_one ((Y - 13 / 16) * 32)
  have h₃ := smoothTransition.nonneg ((15 / 16 - Y) * 32)
  have h₄ := smoothTransition.le_one ((15 / 16 - Y) * 32)
  constructor <;> unfold flattening
  · nlinarith [mul_le_mul h₂ h₄ h₃ zero_le_one]
  · nlinarith [mul_nonneg h₁ h₃]

/-- Low heights are kept. -/
theorem loweredHeight_of_le {Y : ℝ} (hY : Y ≤ 31 / 32) : loweredHeight Y = Y := by
  rw [loweredHeight, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- High heights are pressed together. -/
theorem loweredHeight_of_ge {Y : ℝ} (hY : 1 ≤ Y) : loweredHeight Y = 1 + (Y - 1) / 16 := by
  rw [loweredHeight, smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

/-- The lowering is strictly increasing. -/
theorem strictMono_loweredHeight : StrictMono loweredHeight := by
  intro Y Y' h
  set a := smoothTransition ((Y - 31 / 32) * 32)
  set b := smoothTransition ((Y' - 31 / 32) * 32)
  have hab : a ≤ b := smoothTransition.monotone (by linarith)
  have hb : b ≤ 1 := smoothTransition.le_one _
  rcases le_or_gt Y 1 with hY | hY
  · have e : loweredHeight Y' - loweredHeight Y =
        (1 - b) * (Y' - Y) + b * ((Y' - Y) / 16) + (b - a) * (15 / 16 * (1 - Y)) := by
      simp only [loweredHeight, a, b]; ring
    have h₁ : 0 ≤ (b - a) * (15 / 16 * (1 - Y)) :=
      mul_nonneg (by linarith) (by linarith)
    have h₀ : 0 ≤ b := smoothTransition.nonneg _
    nlinarith [mul_nonneg h₀ (show 0 ≤ Y' - Y by linarith)]
  · rw [loweredHeight_of_ge hY.le, loweredHeight_of_ge (by linarith)]
    linarith

/-- The lowered heights. -/
theorem loweredHeight_mem {Y : ℝ} (hY : Y ∈ Ioo (-1 : ℝ) 2) :
    loweredHeight Y ∈ Ioo (-1 : ℝ) (17 / 16) := by
  constructor
  · have := strictMono_loweredHeight hY.1
    rwa [loweredHeight_of_le (by norm_num)] at this
  · have := strictMono_loweredHeight hY.2
    rwa [loweredHeight_of_ge (Y := 2) (by norm_num),
      show (1 : ℝ) + (2 - 1) / 16 = 17 / 16 by norm_num]
      at this

/-- The share of the end is between zero and one. -/
theorem endShare_mem (w : ℝ) : endShare w ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (turning_mem_Icc w).1 pi_pos.le,
    (div_le_one pi_pos).2 (turning_mem_Icc w).2⟩

/-- The share of the end before and after the middle of a chord. -/
theorem endShare_eq {w : ℝ} :
    (w ≤ -1 → endShare w = 0) ∧ (1 ≤ w → endShare w = 1) :=
  ⟨fun h => by rw [endShare, turning_of_le h, zero_div],
    fun h => by rw [endShare, turning_of_ge h, div_self pi_ne_zero]⟩

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The height at the top of a vertex of a lane to the point `q`. -/
def liftEnd (q : Γ.SidePoint L.mid L.corner) (Y : ℝ) : ℝ :=
  if q.2.1 then loweredHeight Y else Y

/-- The final place across of a lane of the chord at `x`. -/
def chordSlot (x : Γ.SidePoint L.mid L.corner) (w X Y : ℝ) : ℝ :=
  bodySlot x.2.2.1 X + crossShare Y *
    ((1 - endShare w) * (G.slotEnd L x - bodySlot x.2.2.1 (G.pointAcross x)) +
      endShare w * (G.slotEnd L (L.chord x) - bodySlot x.2.2.1 (G.pointAcross (L.chord x))))

/-- The final height of a lane of the chord at `x`. -/
def chordLift (x : Γ.SidePoint L.mid L.corner) (w Y : ℝ) : ℝ :=
  (1 - endShare w) * liftEnd L x Y + endShare w * liftEnd L (L.chord x) Y

/-- The chord at `x` at the stage `s`, in the coordinates of its vertex. -/
def chordMove (s : ℝ) (x : Γ.SidePoint L.mid L.corner) (w : ℝ) : ℝ × ℝ × ℝ :=
  let p := G.chordCoord L x (w, 1 / 2, 0)
  (p.1 + s * (G.chordSlot L x w p.1 p.2.1 - p.1), p.2.1 + s * (chordLift L x w p.2.1 - p.2.1),
    p.2.2 * (1 - s * flattening p.2.1))

/-- The roll round the corner of the exit `y` at the stage `s`, in the coordinates of its
vertex. -/
def rollMove (s : ℝ) (y : Γ.SidePoint L.mid L.corner) (w : ℝ) : ℝ × ℝ × ℝ :=
  let p := G.cornerCoord L y (w, 1 / 2, 0)
  (p.1 + s * (G.cornerSlot L y p.2.2 - p.1), p.2.1 + s * (loweredHeight p.2.1 - p.2.1),
    p.2.2 * (1 - s))

open Classical in
/-- The factor from the chart of a vertex to that of an edge at the exit `y`. -/
def bandFactor (y : Γ.SidePoint L.mid L.corner) : ℝ :=
  if G.tail (Γ.edge y.1) = y.1 then -4 else 4

/-- The piece along the edge of the exit `y` at the stage `s`, in the coordinates of the edge. -/
def bandMove (s : ℝ) (y : Γ.SidePoint L.mid L.corner) (w : ℝ) : ℝ × ℝ × ℝ :=
  let q := G.edgeCoord L y (w, 1 / 2, 0)
  (q.1, q.2.1 + s * (G.bandFactor L y * (G.legSlot L y - legPosition Γ G.base y.1) - q.2.1),
    q.2.2 * (1 - s))

/-- The framing of the chord at the stage `s`. -/
def chordTurn (s : ℝ) (x : Γ.SidePoint L.mid L.corner) (w : ℝ) : ℝ × ℝ × ℝ :=
  (-((1 - s) * bodyFactor s * -(sheetSign x * G.collarWidth L * cos (turning w))),
    -((1 - s) * (2 / π * (1 / (1 + (arch (G.chordMiddle L x) (G.chordRadius L x 0)
      (G.chordSlope L x) w).2 ^ 2)) *
        -(G.chordSlope L x * (sheetSign x * G.collarWidth L) * sin (turning w)))), s)

/-- The framing of the roll at the stage `s`. -/
def rollTurn (s : ℝ) (y : Γ.SidePoint L.mid L.corner) : ℝ × ℝ × ℝ :=
  (-((1 - s) * bodyFactor s * (sheetSign y * G.collarWidth L)), 0, s)

/-- The framing of the piece along an edge at the stage `s`. -/
def bandTurn (s : ℝ) (y : Γ.SidePoint L.mid L.corner) : ℝ × ℝ × ℝ :=
  (0, -((1 - s) * bodyFactor s * (G.bandFactor L y * (sheetSign y * G.collarWidth L))), s)

/-- The loop of a plaquette at the stage `s` at a time. -/
def movedLoop (p : P) (s θ : ℝ) : ℝ × ℝ × ℝ :=
  let x := loopPoint L p (loopIndex θ)
  let w := loopOffset θ
  if w < 2 then G.vertexMap (Γ.vert x.1) (G.chordMove L s x w)
  else if (L.chord x).2.1 then G.vertexMap (Γ.vert (L.chord x).1) (G.rollMove L s (L.chord x) w)
  else G.bandMap (Γ.edge (L.chord x).1) (G.bandMove L s (L.chord x) w)

/-- The framing of the loop of a plaquette at the stage `s` at a time. -/
def movedFraming (p : P) (s θ : ℝ) : ℝ × ℝ × ℝ :=
  let x := loopPoint L p (loopIndex θ)
  let w := loopOffset θ
  if w < 2 then fderiv ℝ (G.vertexMap (Γ.vert x.1)) (G.chordMove L s x w) (G.chordTurn L s x w)
  else if (L.chord x).2.1 then
    fderiv ℝ (G.vertexMap (Γ.vert (L.chord x).1)) (G.rollMove L s (L.chord x) w)
      (G.rollTurn L s (L.chord x))
  else fderiv ℝ (G.bandMap (Γ.edge (L.chord x).1)) (G.bandMove L s (L.chord x) w)
    (G.bandTurn L s (L.chord x))

variable {G L}

/-- At the start a chord is on the collar. -/
theorem chordMove_zero (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.chordMove L 0 x w = G.chordCoord L x (w, 1 / 2, 0) := by
  simp [chordMove]

/-- At the start a roll is on the collar. -/
theorem rollMove_zero (y : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.rollMove L 0 y w = G.cornerCoord L y (w, 1 / 2, 0) := by
  simp [rollMove]

/-- At the start the piece along an edge is on the collar. -/
theorem bandMove_zero (y : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.bandMove L 0 y w = G.edgeCoord L y (w, 1 / 2, 0) := by
  simp [bandMove]

/-- **The moved loop starts on the collar** at height `1 / 2` and offset zero. -/
theorem movedLoop_zero (p : P) (θ : ℝ) : G.movedLoop L p 0 θ = G.collarTube L p (θ, 1 / 2, 0) := by
  simp only [movedLoop, collarTube, chordMove_zero, rollMove_zero, bandMove_zero, gapPiece,
    chordPiece]

/-- The places in the body lie in the chart. -/
theorem bodySlot_mem_chart (top : Bool) {X : ℝ} (hX : X ∈ Ioo (-2 : ℝ) 2) :
    bodySlot top X ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) := by
  have h := bodySlot_mem top hX
  cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;>
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A convex combination of numbers of an interval is in it. -/
theorem blend_mem_Ioo {a b c d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hc : c ∈ Ioo a b)
    (hd : d ∈ Ioo a b) : c + t * (d - c) ∈ Ioo a b :=
  (convex_Ioo a b).add_smul_sub_mem hc hd ht

/-- In the middle of a chord the loop is below `1 / 2`. -/
theorem chordCoord_snd_lt_half (x : Γ.SidePoint L.mid L.corner) {r t w : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hw : w ∈ Ioo (-1 : ℝ) 1) :
    (G.chordCoord L x (w, r, t)).2.1 < 1 / 2 := by
  have h := arch_snd_lt (m := G.chordMiddle L x)
    (chordSlope_mul_radius (G := G) x (Ioo_subset_Icc_self ht)).1.le hw
  have := strictMono_squash h
  rw [squash_neg, show squash 1 = 1 / 2 by rw [squash, arctan_one]; field_simp; norm_num] at this
  simp only [chordCoord]
  linarith

/-- A chord stays in the chart of its vertex. -/
theorem chordMove_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.chordMove L s x w ∈ vertexDom := by
  have hp := chordCoord_mem (G := G) x (q := (w, 1 / 2, 0)) (by norm_num) (by norm_num)
  set p := G.chordCoord L x (w, 1 / 2, 0)
  have hk := endShare_mem w
  have hpx : ∀ q : Γ.SidePoint L.mid L.corner, G.pointAcross q ∈ Ioo (-2 : ℝ) 2 := fun q =>
    ⟨by linarith [(G.pointAcross_mem q).1], by linarith [(G.pointAcross_mem q).2]⟩
  refine ⟨?_, ?_, ?_⟩
  · have hX : p.1 ∈ Ioo (-2 : ℝ) 2 := hp.1
    refine blend_mem_Ioo hs hX ?_
    have hbig : ∀ {u : ℝ}, u ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) → u ∈ Ioo (-2 : ℝ) 2 := fun h =>
      ⟨by linarith [h.1], by linarith [h.2]⟩
    refine hbig ?_
    change G.chordSlot L x w p.1 p.2.1 ∈ _
    set f := fun q : Γ.SidePoint L.mid L.corner =>
      G.slotEnd L q - bodySlot x.2.2.1 (G.pointAcross q) + bodySlot x.2.2.1 p.1
    have hf : ∀ q : Γ.SidePoint L.mid L.corner,
        bodySlot x.2.2.1 p.1 + crossShare p.2.1 * (f q - bodySlot x.2.2.1 p.1) ∈
          Ioo (-(3 / 2) : ℝ) (3 / 2) ∨ p.1 ≠ G.pointAcross q := fun q => by
      by_cases h : p.1 = G.pointAcross q
      · refine Or.inl (blend_mem_Ioo ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
          (bodySlot_mem_chart _ hX) ?_)
        simp only [f, ← h, sub_add_cancel]
        exact G.slotEnd_mem q
      · exact Or.inr h
    rcases le_or_gt w (-1) with h1 | h1
    · have hp1 : p.1 = G.pointAcross x := by
        simp only [p, chordCoord, arch_of_le h1, chordMiddle, chordRadius]
        ring
      have := (hf x).resolve_right (not_not.2 hp1)
      rw [chordSlot, endShare_eq.1 h1]
      convert this using 1
      simp only [f]
      ring
    rcases le_or_gt 1 w with h2 | h2
    · have hp1 : p.1 = G.pointAcross (L.chord x) := by
        simp only [p, chordCoord, arch_of_ge h2, chordMiddle, chordRadius]
        ring
      have := (hf (L.chord x)).resolve_right (not_not.2 hp1)
      rw [chordSlot, endShare_eq.2 h2]
      convert this using 1
      simp only [f]
      ring
    · have hlow : p.2.1 < 27 / 32 := by
        have := chordCoord_snd_lt_half (G := G) x (r := 1 / 2) (t := 0) (by norm_num) ⟨h1, h2⟩
        exact this.trans (by norm_num)
      rw [chordSlot, crossShare_of_le hlow.le, zero_mul, add_zero]
      exact bodySlot_mem_chart x.2.2.1 hX
  · have hY : p.2.1 ∈ Ioo (-1 : ℝ) 2 := hp.2.1
    refine blend_mem_Ioo hs hY ?_
    have hl : ∀ q : Γ.SidePoint L.mid L.corner, liftEnd L q p.2.1 ∈ Ioo (-1 : ℝ) 2 := fun q => by
      unfold liftEnd
      split_ifs
      · exact ⟨(loweredHeight_mem hY).1, by linarith [(loweredHeight_mem hY).2]⟩
      · exact hY
    have := blend_mem_Ioo hk (hl x) (hl (L.chord x))
    simp only [chordLift]
    convert this using 1
    ring
  · have hZ : p.2.2 ∈ Ioo (-1 : ℝ) 1 := hp.2.2
    have hf := flattening_mem p.2.1
    have h0 : 0 ≤ 1 - s * flattening p.2.1 := by nlinarith [hs.1, hs.2, hf.1, hf.2]
    have h1 : 1 - s * flattening p.2.1 ≤ 1 := by nlinarith [hs.1, hf.1]
    change p.2.2 * (1 - s * flattening p.2.1) ∈ _
    constructor <;> nlinarith [hZ.1, hZ.2]

/-- A roll stays in the chart of its vertex. -/
theorem rollMove_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : Γ.SidePoint L.mid L.corner)
    (hy : y.2.1 = true) (w : ℝ) : G.rollMove L s y w ∈ vertexDom := by
  have hp := cornerCoord_mem (G := G) y (q := (w, 1 / 2, 0)) (by norm_num)
  set p := G.cornerCoord L y (w, 1 / 2, 0)
  refine ⟨blend_mem_Ioo hs hp.1 ?_, blend_mem_Ioo hs hp.2.1
    ⟨(loweredHeight_mem hp.2.1).1, by linarith [(loweredHeight_mem hp.2.1).2]⟩, ?_⟩
  · have hb : |G.cornerTilt L y * p.2.2| ≤ G.collarGap L / 16 := by
      have h := abs_cornerTilt_mul_le (G := G) y (z := p.2.2 / 2)
        (by rw [abs_div, abs_two]; linarith [abs_lt.2 hp.2.2])
      rw [← mul_div_assoc, abs_div, abs_two] at h
      linarith
    have hg := (G.collarGap_spec L).2.1
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
    simp only [cornerSlot]
    rcases cornerBase_pointAcross_cases (G := G) hy with ⟨-, hc⟩ | ⟨hc₁, hc₂, hc⟩
    · constructor <;> linarith [hc.1, hc.2]
    · rw [hc]; constructor <;> linarith
  · obtain ⟨h₁, h₂⟩ := hp.2.2
    change p.2.2 * (1 - s) ∈ _
    constructor <;> nlinarith [hs.1, hs.2]

/-- The piece along an edge stays in the chart of the edge. -/
theorem bandMove_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : Γ.SidePoint L.mid L.corner}
    (hy : y.2.1 = false) {w : ℝ} (hw : w ∈ window) : G.bandMove L s y w ∈ bandDom := by
  have hq := edgeCoord_mem (G := G) hy (q := (w, 1 / 2, 0)) hw (by norm_num) (by norm_num)
  refine ⟨hq.1, blend_mem_Ioo hs hq.2.1 ?_, ?_⟩
  · have h := abs_lt.1 (legSlot_mem (G := G) hy).2
    simp only [bandFactor]
    split_ifs <;> constructor <;> linarith
  · obtain ⟨h₁, h₂⟩ := hq.2.2
    change (G.edgeCoord L y (w, 1 / 2, 0)).2.2 * (1 - s) ∈ _
    constructor <;> nlinarith [hs.1, hs.2]

end ThickGraph

end LatticeConjectures.Skein
