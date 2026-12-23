/-
The pieces of the loops on the collar of a drawn thickened ribbon graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.CollarPlace
import Canon.Lemmas.LatticeConjectures.Skein.Model.CollarShape
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The pieces of the loops on the collar

A point of a loop has three parameters: the time `w`, the outward height `r` between `0` and
`1`, and the offset `t` across between `-1` and `1`. A chord is an arch at height `z = ± r` in
the chart of its vertex; where a curve leaves it on the middle of an edge it runs straight along
the band, and where it leaves it on a corner it rolls round to the other sheet.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.chordPiece`: the piece along a chord.
* `LatticeConjectures.Skein.ThickGraph.gapPiece`: the piece between two chords.

## Main results

* `LatticeConjectures.Skein.ThickGraph.gapPiece_eq_chordPiece_before`,
  `LatticeConjectures.Skein.ThickGraph.gapPiece_eq_chordPiece_after`: the pieces fit together.
* `LatticeConjectures.Skein.ThickGraph.isPositiveAt_chordPiece`,
  `LatticeConjectures.Skein.ThickGraph.isPositiveAt_gapPiece`: they are smooth and positive.
-/

open CombinatorialMapB Set RibbonGraphB Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- A map of space is smooth with positive Jacobian at a point. -/
def IsPositiveAt (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  ContDiffAt ℝ ∞ f q ∧
    0 < det3 (fderiv ℝ f q (1, 0, 0)) (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1))

/-- The partial derivatives of a map of space at a point give its differential. -/
theorem isPositiveAt_of_partial {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q a b c : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f q) (ha : HasDerivAt (fun s => f (s, q.2.1, q.2.2)) a q.1)
    (hb : HasDerivAt (fun s => f (q.1, s, q.2.2)) b q.2.1)
    (hc : HasDerivAt (fun s => f (q.1, q.2.1, s)) c q.2.2) (h : 0 < det3 a b c) :
    IsPositiveAt f q := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have e₁ := hd.comp_hasDerivAt (x := q.1)
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have e₂ := hd.comp_hasDerivAt (x := q.2.1)
    ((hasDerivAt_const q.2.1 q.1).prodMk ((hasDerivAt_id q.2.1).prodMk
      (hasDerivAt_const q.2.1 q.2.2)))
  have e₃ := hd.comp_hasDerivAt (x := q.2.2)
    ((hasDerivAt_const q.2.2 q.1).prodMk ((hasDerivAt_const q.2.2 q.2.1).prodMk
      (hasDerivAt_id q.2.2)))
  refine ⟨hf, ?_⟩
  rw [show ((1, 0, 0) : ℝ × ℝ × ℝ) = (1, (0 : ℝ × ℝ)) from rfl, e₁.unique ha, e₂.unique hb,
    e₃.unique hc]
  exact h

/-- A positive map after a map that is positive at a point is positive there. -/
theorem IsPositiveMap.isPositiveAt_comp {g f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N : Set (ℝ × ℝ × ℝ)}
    {q : ℝ × ℝ × ℝ} (hg : IsPositiveMap g N) (hN : IsOpen N) (hf : IsPositiveAt f q)
    (hq : f q ∈ N) : IsPositiveAt (fun x => g (f x)) q := by
  have hgs := hg.contDiffOn.contDiffAt (hN.mem_nhds hq)
  refine ⟨hgs.comp q hf.1, ?_⟩
  have hd := ((hgs.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [det3_map]
  exact mul_pos (hg.det_pos _ hq) hf.2

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- A distance that keeps the places of different points apart. -/
def collarGap : ℝ :=
  letI := Fintype.ofFinite D
  (G.exists_separation (mid := L.mid) (corner := L.corner) L.trivalent).choose

/-- The width of the collar round a loop. -/
def collarWidth : ℝ :=
  G.collarGap L / 8

/-- The depth of the arches over their spans. -/
def collarDepth : ℝ :=
  8 / G.collarGap L

/-- The properties of the distance. -/
theorem collarGap_spec :
    0 < G.collarGap L ∧ G.collarGap L ≤ 1 / 8 ∧
      (∀ x z : Γ.SidePoint L.mid L.corner, Γ.vert z.1 = Γ.vert x.1 → z.2.2.1 = x.2.2.1 → x ≠ z →
        G.collarGap L ≤ |G.pointAcross x - G.pointAcross z|) ∧
      (∀ (x : Γ.SidePoint L.mid L.corner) (d : D), x.2.1 = true → Γ.vert d = Γ.vert x.1 →
        1 / 4 + G.collarGap L ≤ |G.pointAcross x - legPosition Γ G.base d|) ∧
      ∀ x : Γ.SidePoint L.mid L.corner, x.2.1 = false →
        |G.pointAcross x - legPosition Γ G.base x.1| + G.collarGap L ≤ 1 / 4 :=
  letI := Fintype.ofFinite D
  (G.exists_separation (mid := L.mid) (corner := L.corner) L.trivalent).choose_spec

/-- The width is positive and small. -/
theorem collarWidth_pos : 0 < G.collarWidth L ∧ G.collarWidth L ≤ 1 / 64 := by
  obtain ⟨h₀, h₁, -⟩ := G.collarGap_spec L
  constructor <;> simp only [collarWidth] <;> linarith

/-- The sign of the sheet of a point. -/
def sheetSign {mid : E → Bool → ℕ} {corner : D → ℕ} (x : Γ.SidePoint mid corner) : ℝ :=
  if x.2.2.1 then 1 else -1

omit [DecidableEq D] in
/-- A sheet sign is one or minus one. -/
theorem sheetSign_cases {mid : E → Bool → ℕ} {corner : D → ℕ} (x : Γ.SidePoint mid corner) :
    sheetSign x = 1 ∨ sheetSign x = -1 := by
  unfold sheetSign
  split_ifs <;> simp

omit [DecidableEq D] in
/-- The square of a sheet sign. -/
theorem sheetSign_mul_self {mid : E → Bool → ℕ} {corner : D → ℕ} (x : Γ.SidePoint mid corner) :
    sheetSign x * sheetSign x = 1 := by
  rcases sheetSign_cases x with h | h <;> rw [h] <;> norm_num

/-- The place of a point moved across by an offset. -/
def placeAt (x : Γ.SidePoint L.mid L.corner) (t : ℝ) : ℝ :=
  G.pointAcross x + sheetSign x * G.collarWidth L * t

/-- The signed radius of the arch over the chord at a point, moved across by an offset. -/
def chordRadius (x : Γ.SidePoint L.mid L.corner) (t : ℝ) : ℝ :=
  (G.pointAcross (L.chord x) - G.pointAcross x) / 2 + sheetSign x * G.collarWidth L * t

/-- The middle of the arch over the chord at a point. -/
def chordMiddle (x : Γ.SidePoint L.mid L.corner) : ℝ :=
  (G.pointAcross x + G.pointAcross (L.chord x)) / 2

/-- The signed depth of the arch over the chord at a point. -/
def chordSlope (x : Γ.SidePoint L.mid L.corner) : ℝ :=
  if G.pointAcross x < G.pointAcross (L.chord x) then G.collarDepth L else -G.collarDepth L

/-- A chord in the coordinates of its vertex chart. -/
def chordCoord (x : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((arch (G.chordMiddle L x) (G.chordRadius L x q.2.2) (G.chordSlope L x) q.1).1,
    1 + squash (arch (G.chordMiddle L x) (G.chordRadius L x q.2.2) (G.chordSlope L x) q.1).2,
    sheetSign x * q.2.1)

/-- A loop round the corner of its exit `y`, in the coordinates of the vertex chart. -/
def cornerCoord (y : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (G.placeAt L y q.2.2, 1 + squash (roll (height q.2.1) (rollTime q.1)).1,
    sheetSign y * squash (roll (height q.2.1) (rollTime q.1)).2)

open Classical in
/-- A loop along the edge of its exit `y`, in the coordinates of the edge chart. -/
def edgeCoord (y : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (if G.tail (Γ.edge y.1) = y.1 then bandTime q.1 else 1 - bandTime q.1,
    (if G.tail (Γ.edge y.1) = y.1 then -4 else 4) *
      (G.placeAt L y q.2.2 - legPosition Γ G.base y.1),
    sheetSign y * q.2.1)

/-- The piece along the chord at the point `x`, at which a curve enters. -/
def chordPiece (x : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  G.vertexMap (Γ.vert x.1) (G.chordCoord L x q)

/-- The piece from the point `y`, at which a curve leaves a hexagon, to the next chord. -/
def gapPiece (y : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if y.2.1 then G.vertexMap (Γ.vert y.1) (G.cornerCoord L y q)
  else G.bandMap (Γ.edge y.1) (G.edgeCoord L y q)

variable {G L}

/-- An offset moves a place by less than an eighth of the gap. -/
theorem abs_offset_lt (x : Γ.SidePoint L.mid L.corner) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    |sheetSign x * G.collarWidth L * t| < G.collarGap L / 8 := by
  have h := (G.collarGap_spec L).1
  rw [abs_mul, abs_mul]
  have : |sheetSign x| = 1 := by rcases sheetSign_cases x with e | e <;> simp [e]
  rw [this, one_mul, collarWidth, abs_of_pos (show 0 < G.collarGap L / 8 by linarith)]
  nlinarith [abs_lt.2 ⟨ht.1, ht.2⟩]

/-- An offset up to one moves a place by at most an eighth of the gap. -/
theorem abs_offset_le (x : Γ.SidePoint L.mid L.corner) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |sheetSign x * G.collarWidth L * t| ≤ G.collarGap L / 8 := by
  have h := (G.collarGap_spec L).1
  rw [abs_mul, abs_mul, show |sheetSign x| = 1 by rcases sheetSign_cases x with e | e <;> simp [e],
    one_mul, collarWidth, abs_of_pos (show 0 < G.collarGap L / 8 by linarith)]
  exact mul_le_of_le_one_right (by linarith) (abs_le.2 ht)

/-- Offsets of places at one vertex and on one sheet do not collide. -/
theorem eq_of_placeAt_eq {x x' : Γ.SidePoint L.mid L.corner} {t t' : ℝ}
    (hv : Γ.vert x'.1 = Γ.vert x.1) (hs : x'.2.2.1 = x.2.2.1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) (h : G.placeAt L x t = G.placeAt L x' t') : x = x' ∧ t = t' := by
  have h₀ := (G.collarGap_spec L).1
  obtain rfl : x = x' := by
    by_contra hne
    have h₁ := (G.collarGap_spec L).2.2.1 x x' hv hs hne
    have h₂ := abs_le.1 (abs_offset_le x ht (G := G))
    have h₃ := abs_le.1 (abs_offset_le x' ht' (G := G))
    simp only [placeAt] at h
    rcases le_abs.1 h₁ with h₄ | h₄ <;> linarith
  simp only [placeAt, add_right_inj] at h
  exact ⟨rfl, mul_left_cancel₀ (mul_ne_zero
    (by rcases sheetSign_cases x with e | e <;> simp [e]) (G.collarWidth_pos L).1.ne') h⟩

/-- An arch keeps its side and its depth. -/
theorem chordSlope_mul_radius (x : Γ.SidePoint L.mid L.corner) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < G.chordSlope L x * G.chordRadius L x t ∧
      G.chordSlope L x * G.chordRadius L x t = G.collarDepth L * |G.chordRadius L x t| := by
  obtain ⟨h₀, -, hsep, -⟩ := G.collarGap_spec L
  have hs := hsep x (L.chord x) (L.chord_vert x) (L.chord_sheet x) (L.chord_ne x).symm
  have ho := abs_le.1 (abs_offset_le x ht (G := G))
  have hK : 0 < G.collarDepth L := div_pos (by norm_num) h₀
  unfold chordSlope
  split_ifs with h
  · rw [abs_of_neg (sub_neg.2 h)] at hs
    have hR : 0 < G.chordRadius L x t := by unfold chordRadius; linarith
    rw [abs_of_pos hR]
    exact ⟨mul_pos hK hR, rfl⟩
  · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 h))] at hs
    have hR : G.chordRadius L x t < 0 := by unfold chordRadius; linarith
    rw [abs_of_neg hR]
    exact ⟨by nlinarith, by ring⟩

/-- A place moved across stays within the chart of its vertex. -/
theorem placeAt_mem (x : Γ.SidePoint L.mid L.corner) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    G.placeAt L x t ∈ Ioo (-2 : ℝ) 2 := by
  let := Fintype.ofFinite D
  have h := G.pointAcross_mem x
  have h' := abs_lt.1 (abs_offset_lt x ht (G := G))
  have := (G.collarGap_spec L).2.1
  constructor <;> unfold placeAt <;> linarith [h.1, h.2]

/-- A chord lies in the chart of its vertex. -/
theorem chordCoord_mem (x : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ}
    (hr : q.2.1 ∈ Ioo (0 : ℝ) 1) (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) :
    G.chordCoord L x q ∈ vertexDom := by
  let := Fintype.ofFinite D
  have hg := (G.collarGap_spec L).2.1
  have ho := abs_lt.1 (abs_offset_lt x ht (G := G))
  have hX := abs_le.1 (abs_arch_fst_sub_le (G.chordMiddle L x) (G.chordRadius L x q.2.2)
    (G.chordSlope L x) q.1)
  have ha := G.pointAcross_mem x
  have hb := G.pointAcross_mem (L.chord x)
  have hR : |G.chordRadius L x q.2.2| ≤
      |(G.pointAcross (L.chord x) - G.pointAcross x) / 2| + G.collarGap L / 8 := by
    unfold chordRadius
    linarith [abs_add_le ((G.pointAcross (L.chord x) - G.pointAcross x) / 2)
      (sheetSign x * G.collarWidth L * q.2.2), abs_offset_lt x ht (G := G)]
  refine ⟨?_, ?_, ?_⟩
  · rcases abs_cases ((G.pointAcross (L.chord x) - G.pointAcross x) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] at hR <;> unfold chordMiddle at hX <;> constructor <;>
      simp only [chordCoord, chordMiddle] <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · have := squash_mem_Ioo (arch (G.chordMiddle L x) (G.chordRadius L x q.2.2)
      (G.chordSlope L x) q.1).2
    constructor <;> simp only [chordCoord] <;> linarith [this.1, this.2]
  · rcases sheetSign_cases x with e | e <;> constructor <;> simp only [chordCoord, e] <;>
      linarith [hr.1, hr.2]

/-- A loop round a corner lies in the chart of its vertex. -/
theorem cornerCoord_mem (y : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ}
    (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) : G.cornerCoord L y q ∈ vertexDom := by
  have h := placeAt_mem y ht (G := G)
  have h₁ := squash_mem_Ioo (roll (height q.2.1) (rollTime q.1)).1
  have h₂ := squash_mem_Ioo (roll (height q.2.1) (rollTime q.1)).2
  refine ⟨h, ?_, ?_⟩
  · constructor <;> simp only [cornerCoord] <;> linarith [h₁.1, h₁.2]
  · rcases sheetSign_cases y with e | e <;> constructor <;> simp only [cornerCoord, e] <;>
      linarith [h₂.1, h₂.2]

/-- A loop along an edge lies in the chart of the edge. -/
theorem edgeCoord_mem {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false) {q : ℝ × ℝ × ℝ}
    (hw : q.1 ∈ window) (hr : q.2.1 ∈ Ioo (0 : ℝ) 1) (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) :
    G.edgeCoord L y q ∈ bandDom := by
  have hb := bandTime_mem_Ioo hw
  obtain ⟨h₀, -, -, -, hleg⟩ := G.collarGap_spec L
  have hl := hleg y hy
  have ho := abs_lt.1 (abs_offset_lt y ht (G := G))
  have habs := abs_le.1 (show |G.pointAcross y - legPosition Γ G.base y.1| ≤
    1 / 4 - G.collarGap L by linarith)
  refine ⟨?_, ?_, ?_⟩
  · simp only [edgeCoord]
    split_ifs <;> constructor <;> linarith [hb.1, hb.2]
  · simp only [edgeCoord, placeAt]
    split_ifs <;> constructor <;> linarith
  · rcases sheetSign_cases y with e | e <;> constructor <;> simp only [edgeCoord, e] <;>
      linarith [hr.1, hr.2]

/-- The start of the tail of an edge. -/
theorem flip_tail_of_ne (G : ThickGraph Γ) {d : D} (h : G.tail (Γ.edge d) ≠ d) :
    Γ.flip (G.tail (Γ.edge d)) = d := by
  rcases (Γ.edge_eq_iff d (G.tail (Γ.edge d))).1 (G.edge_tail _).symm with e | e
  · exact absurd e h
  · rw [e, Γ.flip_flip]

/-- A time in a gap whose blends are those of the time `w` of the chord before gives the point of
that chord. -/
theorem gapPiece_eq_chordPiece_start (x : Γ.SidePoint L.mid L.corner) {w u r t : ℝ}
    (hw : w ∈ Icc 1 √5) (hu : u ∈ window) (hr : r ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hroll : (L.chord x).2.1 = true → rollTime u = -√(6 - w ^ 2))
    (hband : (L.chord x).2.1 = false → bandTime u = squash (w ^ 2 - 2) / 4) :
    G.gapPiece L (L.chord x) (u, r, t) = G.chordPiece L x (w, r, t) := by
  have hsign : sheetSign (L.chord x) = sheetSign x := by simp only [sheetSign, L.chord_sheet]
  have hw5 : w ^ 2 ≤ 5 := (le_sqrt (by linarith [hw.1]) (by norm_num)).1 hw.2
  have harch : arch (G.chordMiddle L x) (G.chordRadius L x t) (G.chordSlope L x) w =
      (G.placeAt L (L.chord x) t, w ^ 2 - 2) := by
    rw [arch_of_ge hw.1]
    simp only [chordMiddle, chordRadius, placeAt, hsign, Prod.mk.injEq, and_true]
    ring
  rw [chordPiece, gapPiece, chordCoord, harch]
  rcases Bool.eq_false_or_eq_true (L.chord x).2.1 with hc | hc
  · rw [if_pos hc, L.chord_vert, cornerCoord, hroll hc]
    have hs : √(6 - w ^ 2) ^ 2 = 6 - w ^ 2 := sq_sqrt (by linarith)
    have h1 : 1 ≤ √(6 - w ^ 2) := le_sqrt_of_sq_le (by linarith)
    have e : (4 : ℝ) - (-√(6 - w ^ 2)) ^ 2 = w ^ 2 - 2 := by rw [neg_sq, hs]; ring
    rw [roll_of_le (by linarith)]
    simp only [e, hsign, squash_height ⟨(by linarith [hr.1] : -1 < r), hr.2⟩]
  · rw [if_neg (by simp [hc])]
    have hb := hband hc
    have hq := squash_mem_Ioo (w ^ 2 - 2)
    have hmem := edgeCoord_mem (G := G) (q := (u, r, t)) hc hu hr ht
    by_cases hd : G.tail (Γ.edge (L.chord x).1) = (L.chord x).1
    · rw [G.bandMap_start _ _ hmem (by simp only [edgeCoord, if_pos hd, hb]; linarith [hq.2]),
        hd, L.chord_vert]
      simp only [edgeCoord, if_pos hd, hb, hsign]
      refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring
    · rw [G.bandMap_end _ _ hmem (by simp only [edgeCoord, if_neg hd, hb]; linarith [hq.2]),
        flip_tail_of_ne G hd, L.chord_vert]
      simp only [edgeCoord, if_neg hd, hb, hsign]
      refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring

/-- At the start of the gap the piece of the gap continues the chord. -/
theorem gapPiece_eq_chordPiece_before (x : Γ.SidePoint L.mid L.corner) {w r t : ℝ}
    (hw : w ∈ Ioc (19 / 10 : ℝ) (81 / 40)) (hr : r ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    G.gapPiece L (L.chord x) (w, r, t) = G.chordPiece L x (w, r, t) :=
  gapPiece_eq_chordPiece_start x
    ⟨by linarith [hw.1], le_sqrt_of_sq_le (by nlinarith [hw.1, hw.2])⟩
    ⟨hw.1, by linarith [hw.2]⟩ hr ht (fun _ => rollTime_of_le hw.2) fun _ => bandTime_of_le hw.2

/-- A time in a gap whose blends are those of the time `w` of the chord after gives the point of
that chord. -/
theorem gapPiece_eq_chordPiece_end (y : Γ.SidePoint L.mid L.corner) {w u r t : ℝ}
    (hw : w ∈ Icc (-√5) (-1)) (hu : u ∈ window) (hr : r ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hroll : y.2.1 = true → rollTime u = √(6 - w ^ 2))
    (hband : y.2.1 = false → bandTime u = 1 - squash (w ^ 2 - 2) / 4) :
    G.gapPiece L y (u, r, t) = G.chordPiece L (joinPoint y) (w, r, t) := by
  let := Fintype.ofFinite D
  have hw5 : w ^ 2 ≤ 5 := by
    rw [← neg_sq]
    exact (le_sqrt (by linarith [hw.2]) (by norm_num)).1 (by linarith [hw.1])
  rw [chordPiece, gapPiece, chordCoord]
  dsimp only
  rw [arch_of_le hw.2]
  rcases Bool.eq_false_or_eq_true y.2.1 with hc | hc
  · obtain ⟨hd, -, hs⟩ := joinPoint_corner hc
    have hsign : sheetSign (joinPoint y) = -sheetSign y := by
      simp only [sheetSign, hs]; cases y.2.2.1 <;> simp
    rw [if_pos hc, cornerCoord, hroll hc, hd]
    have hsq : √(6 - w ^ 2) ^ 2 = 6 - w ^ 2 := sq_sqrt (by linarith)
    have h1 : 1 ≤ √(6 - w ^ 2) := le_sqrt_of_sq_le (by linarith)
    rw [roll_of_ge h1, squash_neg, squash_height ⟨by linarith [hr.1], hr.2⟩]
    simp only [placeAt, hsq]
    refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [chordMiddle, chordRadius, hsign, G.pointAcross_joinPoint_corner hc]
      ring
    · simp only
      ring_nf
    · simp only [hsign]
      ring
  · obtain ⟨hd, -, hs⟩ := joinPoint_mid hc
    have hsign : sheetSign (joinPoint y) = sheetSign y := by simp only [sheetSign, hs]
    have hp := G.pointAcross_joinPoint_mid hc
    rw [if_neg (by simp [hc]), hd]
    have hb := hband hc
    have hq := squash_mem_Ioo (w ^ 2 - 2)
    have hmem := edgeCoord_mem (G := G) (q := (u, r, t)) hc hu hr ht
    by_cases ht' : G.tail (Γ.edge y.1) = y.1
    · rw [G.bandMap_end _ _ hmem (by simp only [edgeCoord, if_pos ht', hb]; linarith [hq.2]), ht']
      simp only [edgeCoord, if_pos ht', hb, placeAt, chordMiddle, chordRadius, hsign]
      refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only
      · linarith
      · ring_nf
    · have he : G.tail (Γ.edge y.1) = Γ.flip y.1 := by
        have := flip_tail_of_ne G ht'
        rw [← this, Γ.flip_flip, this]
      rw [G.bandMap_start _ _ hmem (by simp only [edgeCoord, if_neg ht', hb]; linarith [hq.2]), he]
      simp only [edgeCoord, if_neg ht', hb, placeAt, chordMiddle, chordRadius, hsign]
      refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only
      · linarith
      · ring_nf

/-- At the end of the gap the piece of the gap runs into the next chord. -/
theorem gapPiece_eq_chordPiece_after (y : Γ.SidePoint L.mid L.corner) {w r t : ℝ}
    (hw : w ∈ Ico (83 / 40 : ℝ) (11 / 5)) (hr : r ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    G.gapPiece L y (w, r, t) = G.chordPiece L (joinPoint y) (w - 41 / 10, r, t) :=
  gapPiece_eq_chordPiece_end y
    ⟨by linarith [hw.1, (le_sqrt_of_sq_le (by norm_num) : (81 / 40 : ℝ) ≤ √5)],
      by linarith [hw.2]⟩
    ⟨by linarith [hw.1], hw.2⟩ hr ht (fun _ => by rw [rollTime_of_ge hw.1]; ring_nf) fun _ => by
      rw [bandTime_of_ge hw.1]; ring_nf

/-- A chord is smooth and positive in its coordinates. -/
theorem isPositiveAt_chordCoord (x : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ}
    (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) : IsPositiveAt (G.chordCoord L x) q := by
  have hκ := (chordSlope_mul_radius x (Ioo_subset_Icc_self ht) (G := G)).1
  set m := G.chordMiddle L x
  set κ := G.chordSlope L x
  set R := G.chordRadius L x q.2.2 with hR
  have hT := hasDerivAt_turning q.1
  set T := deriv turning q.1
  set σ := sheetSign x
  set W := G.collarWidth L
  have hWpos : 0 < W := (G.collarWidth_pos L).1
  have hσ : σ * σ = 1 := sheetSign_mul_self x
  have hrad : HasDerivAt (fun s => G.chordRadius L x s) (σ * W) q.2.2 := by
    simpa [chordRadius] using ((hasDerivAt_id q.2.2).const_mul (σ * W)).const_add
      ((G.pointAcross (L.chord x) - G.pointAcross x) / 2)
  set S := 2 / π * (1 / (1 + (arch m R κ q.1).2 ^ 2))
  have hS : 0 < S := squash_deriv_pos _
  have hsm : ContDiffAt ℝ ∞ (G.chordCoord L x) q := by
    have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
    have hR' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G.chordRadius L x p.2.2 := by
      unfold chordRadius
      exact contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
    have ht' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => turning p.1 := contDiff_turning.comp hw
    unfold chordCoord arch
    exact ((contDiff_const.sub (hR'.mul (contDiff_cos.comp ht'))).prodMk
      ((contDiff_const.add (contDiff_squash.comp (((hw.pow 2).sub contDiff_const).sub
        ((contDiff_const.mul hR').mul (contDiff_sin.comp ht'))))).prodMk
        (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))).contDiffAt
  refine isPositiveAt_of_partial hsm
    (a := (R * sin (turning q.1) * T, S * (2 * q.1 - κ * R * (cos (turning q.1) * T)), 0))
    (b := (0, 0, σ))
    (c := (-(σ * W * cos (turning q.1)), S * -(κ * (σ * W) * sin (turning q.1)), 0)) ?_ ?_ ?_ ?_
  · dsimp only [chordCoord]
    refine HasDerivAt.prodMk ?_
      (HasDerivAt.prodMk (HasDerivAt.const_add 1 ?_) (hasDerivAt_const ..))
    · exact ((hT.cos.const_mul R).const_sub m).congr_deriv (by ring)
    · exact ((hasDerivAt_squash _).comp q.1 (((((hasDerivAt_id q.1).pow 2).sub_const 2).sub
        (hT.sin.const_mul (κ * R))))).congr_deriv (by simp [S, arch, R]; try ring)
  · dsimp only [chordCoord]
    refine HasDerivAt.prodMk (hasDerivAt_const ..) (HasDerivAt.prodMk (hasDerivAt_const ..) ?_)
    simpa using (hasDerivAt_id q.2.1).const_mul σ
  · dsimp only [chordCoord]
    refine HasDerivAt.prodMk ?_
      (HasDerivAt.prodMk (HasDerivAt.const_add 1 ?_) (hasDerivAt_const ..))
    · exact ((hrad.mul_const (cos (turning q.1))).const_sub m).congr_deriv (by ring)
    · exact ((hasDerivAt_squash _).comp q.2.2 (((hrad.const_mul κ).mul_const
        (sin (turning q.1))).const_sub (q.1 ^ 2 - 2))).congr_deriv (by simp [S, arch, R]; try ring)
  · simp only [det3]
    have key : 0 < κ * R * T - 2 * q.1 * cos (turning q.1) := by
      rcases eq_or_ne q.1 0 with h0 | h0
      · have hT0 : 0 < T := deriv_turning_pos (by rw [h0]; constructor <;> norm_num)
        rw [h0]
        nlinarith
      · nlinarith [mul_cos_turning_neg h0, mul_nonneg hκ.le (deriv_turning_nonneg q.1)]
    have e := sin_sq_add_cos_sq (turning q.1)
    calc (0 : ℝ) < W * S * (κ * R * T - 2 * q.1 * cos (turning q.1)) :=
          mul_pos (mul_pos hWpos hS) key
      _ = _ := by linear_combination (-(σ * σ * W * S * κ * R * T)) * e +
        (-(W * S * (κ * R * T - 2 * q.1 * cos (turning q.1)))) * hσ

/-- A loop round a corner is smooth and positive in its coordinates. -/
theorem isPositiveAt_cornerCoord (y : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ}
    (hw : q.1 ∈ window) (hr : q.2.1 ∈ Ioo (0 : ℝ) 1) : IsPositiveAt (G.cornerCoord L y) q := by
  set σ := sheetSign y
  set W := G.collarWidth L
  have hWpos : 0 < W := (G.collarWidth_pos L).1
  have hσ : σ * σ = 1 := sheetSign_mul_self y
  obtain ⟨v', hv', hv⟩ := exists_hasDerivAt_rollTime hw
  have hρ := hasDerivAt_height hr
  set ρ' := 1 / cos (π / 2 * q.2.1) ^ 2 * (π / 2)
  have hρ' : 0 < ρ' := by have := cos_height_pos hr; positivity
  set ρ := height q.2.1 with hρdef
  set v := rollTime q.1 with hvdef
  have hρpos : 0 < ρ := height_pos hr
  have hT : HasDerivAt (fun s => turning (rollTime s)) (deriv turning v * v') q.1 :=
    HasDerivAt.comp (h₂ := turning) q.1 (hasDerivAt_turning v) hv
  set T := deriv turning v
  set SY := 2 / π * (1 / (1 + (roll ρ v).1 ^ 2))
  set SZ := 2 / π * (1 / (1 + (roll ρ v).2 ^ 2))
  have hSY : 0 < SY := squash_deriv_pos _
  have hSZ : 0 < SZ := squash_deriv_pos _
  have hsm : ContDiffAt ℝ ∞ (G.cornerCoord L y) q := by
    have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => rollTime p.1) q :=
      (contDiffAt_rollTime hw).comp q contDiffAt_fst
    have hh : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => height p.2.1) q :=
      ContDiffAt.comp (g := height) q (contDiffAt_height hr) (contDiffAt_fst.comp q contDiffAt_snd)
    have ht : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => turning (rollTime p.1)) q :=
      contDiff_turning.contDiffAt.comp q hv
    unfold cornerCoord placeAt roll
    exact (contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_snd.comp q contDiffAt_snd))).prodMk
      ((contDiffAt_const.add (contDiff_squash.contDiffAt.comp q
        ((contDiffAt_const.sub (hv.pow 2)).add
          (hh.mul (contDiff_sin.contDiffAt.comp q ht))))).prodMk
      (contDiffAt_const.mul (contDiff_squash.contDiffAt.comp q
        (hh.mul (contDiff_cos.contDiffAt.comp q ht)))))
  refine isPositiveAt_of_partial hsm
    (a := (0, SY * ((-2 * v + ρ * (cos (turning v) * T)) * v'),
      σ * (SZ * (-(ρ * (sin (turning v) * T)) * v'))))
    (b := (0, SY * (ρ' * sin (turning v)), σ * (SZ * (ρ' * cos (turning v)))))
    (c := (σ * W, 0, 0)) ?_ ?_ ?_ ?_
  · dsimp only [cornerCoord, placeAt, roll]
    refine HasDerivAt.prodMk (hasDerivAt_const ..) (HasDerivAt.prodMk (HasDerivAt.const_add 1 ?_)
      (HasDerivAt.const_mul σ ?_))
    · exact ((hasDerivAt_squash _).comp q.1 (((hv.pow 2).const_sub 4).add
        (hT.sin.const_mul ρ))).congr_deriv (by
          simp only [SY, roll, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, pow_one,
            Nat.add_one_sub_one, ← hvdef]
          ring)
    · exact ((hasDerivAt_squash _).comp q.1 (hT.cos.const_mul ρ)).congr_deriv
        (by simp only [SZ, roll, ← hvdef]; ring)
  · dsimp only [cornerCoord, placeAt, roll]
    refine HasDerivAt.prodMk (hasDerivAt_const ..) (HasDerivAt.prodMk (HasDerivAt.const_add 1 ?_)
      (HasDerivAt.const_mul σ ?_))
    · exact ((hasDerivAt_squash _).comp q.2.1 ((hρ.mul_const _).const_add _)).congr_deriv
        (by simp [SY, roll, hρdef, hvdef])
    · exact ((hasDerivAt_squash _).comp q.2.1 (hρ.mul_const _)).congr_deriv
        (by simp [SZ, roll, hρdef, hvdef])
  · dsimp only [cornerCoord, placeAt, roll]
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk (hasDerivAt_const ..) (hasDerivAt_const ..))
    exact (((hasDerivAt_id q.2.2).const_mul (σ * W)).const_add
      (G.pointAcross y)).congr_deriv (by ring)
  · simp only [det3]
    have key : 0 < ρ * T - 2 * v * cos (turning v) := by
      rcases eq_or_ne v 0 with h0 | h0
      · have hT0 : 0 < T := deriv_turning_pos (by rw [h0]; constructor <;> norm_num)
        rw [h0]
        nlinarith
      · nlinarith [mul_cos_turning_neg h0, mul_nonneg hρpos.le (deriv_turning_nonneg v)]
    have e := sin_sq_add_cos_sq (turning v)
    calc (0 : ℝ) < W * SY * SZ * v' * ρ' * (ρ * T - 2 * v * cos (turning v)) :=
          mul_pos (by positivity) key
      _ = _ := by linear_combination (-(σ * σ * W * SY * SZ * v' * ρ' * ρ * T)) * e +
        (-(W * SY * SZ * v' * ρ' * (ρ * T - 2 * v * cos (turning v)))) * hσ

/-- A loop along an edge is smooth and positive in its coordinates. -/
theorem isPositiveAt_edgeCoord (y : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ}
    (hw : q.1 ∈ window) : IsPositiveAt (G.edgeCoord L y) q := by
  classical
  set σ := sheetSign y
  set W := G.collarWidth L
  have hWpos : 0 < W := (G.collarWidth_pos L).1
  have hσ : σ * σ = 1 := sheetSign_mul_self y
  obtain ⟨b', hb', hb⟩ := exists_hasDerivAt_bandTime
    (Ioo_subset_Ioo (by norm_num) (by norm_num) hw)
  set ε : ℝ := if G.tail (Γ.edge y.1) = y.1 then 1 else -1 with hε
  have hεε : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hform : G.edgeCoord L y = fun p => ((1 - ε) / 2 + ε * bandTime p.1,
      -4 * ε * (G.pointAcross y + σ * W * p.2.2 - legPosition Γ G.base y.1), σ * p.2.1) := by
    funext p
    simp only [edgeCoord, placeAt, hε]
    split_ifs <;> simp only [σ, W, Prod.mk.injEq] <;> exact ⟨by ring, by ring, trivial⟩
  rw [hform]
  refine isPositiveAt_of_partial ?_ (a := (ε * b', 0, 0)) (b := (0, 0, σ))
    (c := (0, -4 * ε * (σ * W), 0)) ?_ ?_ ?_ ?_
  · exact ((contDiff_const.add (contDiff_const.mul (contDiff_bandTime.comp contDiff_fst))).prodMk
      ((contDiff_const.mul ((contDiff_const.add (contDiff_const.mul
        (contDiff_snd.comp contDiff_snd))).sub contDiff_const)).prodMk
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))).contDiffAt
  · dsimp only
    exact ((hb.const_mul ε).const_add _).prodMk ((hasDerivAt_const ..).prodMk (hasDerivAt_const ..))
  · dsimp only
    refine HasDerivAt.prodMk (hasDerivAt_const ..) (HasDerivAt.prodMk (hasDerivAt_const ..) ?_)
    simpa using (hasDerivAt_id q.2.1).const_mul σ
  · dsimp only
    refine HasDerivAt.prodMk (hasDerivAt_const ..) (HasDerivAt.prodMk ?_ (hasDerivAt_const ..))
    simpa using ((((hasDerivAt_id q.2.2).const_mul (σ * W)).const_add (G.pointAcross y)).sub_const
      (legPosition Γ G.base y.1)).const_mul (-4 * ε)
  · simp only [det3]
    calc (0 : ℝ) < 4 * W * b' := by positivity
      _ = _ := by linear_combination (-(4 * W * b' * (σ * σ))) * hεε + (-(4 * W * b')) * hσ

/-- A chord piece is smooth and positive. -/
theorem isPositiveAt_chordPiece (x : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ}
    (hr : q.2.1 ∈ Ioo (0 : ℝ) 1) (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) :
    IsPositiveAt (G.chordPiece L x) q :=
  (G.vertexMap_positive _).isPositiveAt_comp isOpen_vertexDom (isPositiveAt_chordCoord x ht)
    (chordCoord_mem x hr ht)

/-- A gap piece is smooth and positive. -/
theorem isPositiveAt_gapPiece (y : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ}
    (hw : q.1 ∈ window) (hr : q.2.1 ∈ Ioo (0 : ℝ) 1) (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) :
    IsPositiveAt (G.gapPiece L y) q := by
  rcases Bool.eq_false_or_eq_true y.2.1 with hc | hc
  · have e : G.gapPiece L y = fun p => G.vertexMap (Γ.vert y.1) (G.cornerCoord L y p) := by
      funext p; rw [gapPiece, if_pos hc]
    rw [e]
    exact (G.vertexMap_positive _).isPositiveAt_comp isOpen_vertexDom
      (isPositiveAt_cornerCoord y hw hr) (cornerCoord_mem y ht)
  · have e : G.gapPiece L y = fun p => G.bandMap (Γ.edge y.1) (G.edgeCoord L y p) := by
      funext p; rw [gapPiece, if_neg (by simp [hc])]
    rw [e]
    exact (G.bandMap_positive _).isPositiveAt_comp isOpen_bandDom (isPositiveAt_edgeCoord y hw)
      (edgeCoord_mem hc hw hr ht)

end ThickGraph

end LatticeConjectures.Skein
