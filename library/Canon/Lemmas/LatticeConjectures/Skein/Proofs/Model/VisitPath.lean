/-
The visits of plaquette curves to a vertex, drawn on the boundary of a box.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.BodyFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarPieces
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Flags
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits

/-!
# The visits of the curves in the box of a vertex

Between two middles of edges a curve stays at one vertex: its chords and the turns round corners
are drawn in the coordinates `(x, v, ζ)` of a box, a chord on a face `ζ = ± 1` and a turn on the
front `v = 1`. The visit is a path that is injective in time and offset, and two visits meet only
when one is the other or its reverse. The coordinates of the bodies carry the visits to the
loops on the collar.

## Main definitions

* `LatticeConjectures.Skein.visitCorners`: the number of corners in a visit.
* `LatticeConjectures.Skein.ThickGraph.visitPath`: a visit in the coordinates of the box.

## Main results

* `LatticeConjectures.Skein.ThickGraph.continuousOn_visitPath`: it is continuous.
* `LatticeConjectures.Skein.ThickGraph.visitPath_mem_boundary`: it lies on the sheets and the
  front.
* `LatticeConjectures.Skein.ThickGraph.visitPath_reverse`: the visit backwards.
* `LatticeConjectures.Skein.ThickGraph.visitPath_eq_cases`: when two visits meet.
* `LatticeConjectures.Skein.ThickGraph.bodyPoint_boxChord`,
  `LatticeConjectures.Skein.ThickGraph.bodyPoint_boxRoll`: the coordinates of the loops.
-/

open CombinatorialMapB Set Function Real

noncomputable section

namespace LatticeConjectures.Skein

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P}

/-- The corners that a curve turns in the visit from the point `x`: one fewer than the hexagons
of the visit. -/
def visitCorners (L : PlaquetteCurves Γ P) (x : Γ.SidePoint L.mid L.corner) : ℕ :=
  L.visitLength x - 1

/-- A visit from a middle ends at a middle. -/
theorem visitCorners_spec {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    (L.next^[visitCorners L x + 1] x).2.1 = false := by
  obtain ⟨h, h'⟩ := L.visitLength_spec hx
  rw [visitCorners, Nat.sub_add_cancel h]
  exact h'

/-- Before the end of a visit all points are on corners. -/
theorem visitCorners_corner {x : Γ.SidePoint L.mid L.corner} {j : ℕ}
    (hj : j < visitCorners L x) : (L.next^[j + 1] x).2.1 = true :=
  L.side_iterate_of_lt j.succ_pos (Nat.add_lt_of_lt_sub hj)

/-- The two conditions determine the corners of a visit. -/
theorem visitCorners_eq {x : Γ.SidePoint L.mid L.corner} {k : ℕ}
    (hk : ∀ j < k, (L.next^[j + 1] x).2.1 = true) (hend : (L.next^[k + 1] x).2.1 = false) :
    visitCorners L x = k := by
  have hle : L.visitLength x ≤ k + 1 := Nat.sInf_le ⟨k.succ_pos, hend⟩
  obtain ⟨h0, h1⟩ : 0 < L.visitLength x ∧ (L.next^[L.visitLength x] x).2.1 = false :=
    Nat.sInf_mem (s := {r | 0 < r ∧ (L.next^[r] x).2.1 = false}) ⟨k + 1, k.succ_pos, hend⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [hm] at hle h1
  rw [visitCorners, hm, Nat.succ_sub_one]
  by_contra hne
  exact Bool.false_ne_true (h1.symm.trans (hk m (by omega)))

/-- Where a chord of a visit leaves, it meets a corner, except at the end. -/
theorem chord_visit_corner {x : Γ.SidePoint L.mid L.corner} {m : ℕ} (hm : m < visitCorners L x) :
    (L.chord (L.next^[m] x)).2.1 = true := by
  have h := visitCorners_corner hm
  rwa [iterate_succ_apply', PlaquetteCurves.next, joinPoint_side] at h

/-- The point at which a visit leaves is a middle. -/
theorem chord_visit_mid {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    (L.chord (L.next^[visitCorners L x] x)).2.1 = false := by
  have h := visitCorners_spec hx
  rwa [iterate_succ_apply', PlaquetteCurves.next, joinPoint_side] at h

/-- A visit stays at one vertex. -/
theorem vert_iterate_next (x : Γ.SidePoint L.mid L.corner) :
    ∀ m, m ≤ visitCorners L x → Γ.vert (L.next^[m] x).1 = Γ.vert x.1
  | 0, _ => rfl
  | _ + 1, hm => L.vert_iterate_of_lt (Nat.add_lt_of_lt_sub hm)

/-- The points of the visit backwards. -/
theorem iterate_next_reverse (x : Γ.SidePoint L.mid L.corner) {m : ℕ}
    (hm : m ≤ visitCorners L x) :
    L.next^[m] (L.chord (L.next^[visitCorners L x] x)) =
      L.chord (L.next^[visitCorners L x - m] x) :=
  L.iterate_next_chord x _ m hm

/-- The visit backwards is as long. -/
theorem visitCorners_reverse {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    visitCorners L (L.chord (L.next^[visitCorners L x] x)) = visitCorners L x := by
  refine visitCorners_eq (fun j hj => ?_) ?_
  · rw [iterate_next_reverse x hj]
    exact chord_visit_corner (by omega)
  · rw [iterate_succ_apply', iterate_next_reverse x le_rfl, Nat.sub_self, iterate_zero_apply,
      PlaquetteCurves.next, L.chord_chord, joinPoint_side]
    exact hx

/-- A point is in one visit from a middle, at one place. -/
theorem iterate_next_inj {x x' : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (hx' : x'.2.1 = false) {m m' : ℕ} (hm : m ≤ visitCorners L x) (hm' : m' ≤ visitCorners L x')
    (h : L.next^[m'] x' = L.next^[m] x) : x' = x ∧ m' = m := by
  wlog hle : m ≤ m' generalizing x x' m m'
  · exact (this hx' hx hm' hm h.symm (le_of_not_ge hle)).imp Eq.symm Eq.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterate_add_apply] at h
  have hj : L.next^[j] x' = x := L.isCurveFamily.next_injective.iterate m h
  rcases j with _ | j
  · exact ⟨hj, rfl⟩
  · have h' := visitCorners_corner (L := L) (x := x') (j := j) (by omega)
    rw [hj, hx] at h'
    exact absurd h' Bool.false_ne_true

namespace ThickGraph

variable (G : ThickGraph Γ) (L)

/-- A chord in the coordinates of the box: the sheet is a face, the upper end is the front. -/
def boxChord (x : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((arch (G.chordMiddle L x) (G.chordRadius L x q.2) (G.chordSlope L x) q.1).1,
    1 / 3 + 2 * (1 + squash (arch (G.chordMiddle L x) (G.chordRadius L x q.2)
      (G.chordSlope L x) q.1).2) / (3 * (1 + squash 3)),
    sheetSign x)

/-- A turn round a corner in the coordinates of the box: straight across the front. -/
def boxRoll (y : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (G.placeAt L y q.2, 1, -sheetSign y * q.1)

/-- The segment number `i` of the visit from `x`: chords have even and turns odd numbers. -/
def visitSegment (x : Γ.SidePoint L.mid L.corner) (i : ℕ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if Even i then G.boxChord L (L.next^[i / 2] x) (√5 * (2 * q.1 - 1), q.2)
  else G.boxRoll L (L.chord (L.next^[i / 2] x)) (2 * q.1 - 1, q.2)

/-- The visit from `x`, for times from `0` to `2 * visitCorners L x + 1` and offsets between `-1`
and `1`. -/
def visitPath (x : Γ.SidePoint L.mid L.corner) (θ t : ℝ) : ℝ × ℝ × ℝ :=
  G.visitSegment L x (min ⌊θ⌋₊ (2 * visitCorners L x))
    (θ - (min ⌊θ⌋₊ (2 * visitCorners L x) : ℕ), t)

variable {G L}

/-- The scale of the upper end is positive. -/
theorem squash_three_pos : 0 < 1 + squash 3 := by
  linarith [(squash_mem_Ioo 3).1]

/-- The end of a chord where it leaves. -/
theorem boxChord_end (x : Γ.SidePoint L.mid L.corner) (t : ℝ) :
    G.boxChord L x (√5, t) = (G.placeAt L (L.chord x) t, 1, sheetSign x) := by
  have h : (1 : ℝ) ≤ √5 := le_sqrt_of_sq_le (by norm_num)
  have hs : sheetSign (L.chord x) = sheetSign x := by simp only [sheetSign, L.chord_sheet]
  have h3 := squash_three_pos.ne'
  rw [boxChord, arch_of_ge h, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num only
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [chordMiddle, chordRadius, placeAt, hs]
    ring
  · field_simp
    ring

/-- The end of a chord where it enters. -/
theorem boxChord_start (x : Γ.SidePoint L.mid L.corner) (t : ℝ) :
    G.boxChord L x (-√5, t) =
      (G.pointAcross x - sheetSign x * G.collarWidth L * t, 1, sheetSign x) := by
  have h : (1 : ℝ) ≤ √5 := le_sqrt_of_sq_le (by norm_num)
  have h3 := squash_three_pos.ne'
  rw [boxChord, arch_of_le (by linarith : -√5 ≤ (-1 : ℝ)), neg_sq,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num only
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [chordMiddle, chordRadius]
    ring
  · field_simp
    ring

/-- A chord backwards. -/
theorem boxChord_chord (x : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ) :
    G.boxChord L (L.chord x) (-q) = G.boxChord L x q := by
  let := Fintype.ofFinite D
  have hs : sheetSign (L.chord x) = sheetSign x := by simp only [sheetSign, L.chord_sheet]
  have hne : G.pointAcross (L.chord x) ≠ G.pointAcross x := fun e => L.chord_ne x
    (G.pointAcross_injective L.trivalent (L.chord_vert x) (L.chord_sheet x) e.symm).symm
  have hm : G.chordMiddle L (L.chord x) = G.chordMiddle L x := by
    simp only [chordMiddle, L.chord_chord]
    ring
  have hR : G.chordRadius L (L.chord x) (-q.2) = -G.chordRadius L x q.2 := by
    simp only [chordRadius, L.chord_chord, hs]
    ring
  have hκ : G.chordSlope L (L.chord x) = -G.chordSlope L x := by
    simp only [chordSlope, L.chord_chord]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, if_neg h.not_gt, neg_neg]
    · rw [if_neg h.not_gt, if_pos h]
  simp only [boxChord, Prod.fst_neg, Prod.snd_neg, hm, hR, hκ, hs, arch, turning_neg, cos_pi_sub,
    sin_pi_sub, neg_sq, neg_mul_neg]

/-- A turn backwards. -/
theorem boxRoll_joinPoint {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) (q : ℝ × ℝ) :
    G.boxRoll L (joinPoint y) (-q) = G.boxRoll L y q := by
  let := Fintype.ofFinite D
  obtain ⟨-, -, hs⟩ := joinPoint_corner hy
  have hσ : sheetSign (joinPoint y) = -sheetSign y := by
    simp only [sheetSign, hs]
    cases y.2.2.1 <;> simp
  simp only [boxRoll, placeAt, G.pointAcross_joinPoint_corner hy, hσ, Prod.fst_neg, Prod.snd_neg,
    neg_neg, mul_neg, neg_mul]

/-- A turn starts where the chord before it ends. -/
theorem boxRoll_start (x : Γ.SidePoint L.mid L.corner) (t : ℝ) :
    G.boxRoll L (L.chord x) (-1, t) = G.boxChord L x (√5, t) := by
  have hs : sheetSign (L.chord x) = sheetSign x := by simp only [sheetSign, L.chord_sheet]
  rw [boxChord_end]
  simp [boxRoll, hs]

/-- A turn ends where the chord after it starts. -/
theorem boxRoll_end {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) (t : ℝ) :
    G.boxRoll L y (1, t) = G.boxChord L (joinPoint y) (-√5, t) := by
  let := Fintype.ofFinite D
  obtain ⟨-, -, hs⟩ := joinPoint_corner hy
  have hσ : sheetSign (joinPoint y) = -sheetSign y := by
    simp only [sheetSign, hs]
    cases y.2.2.1 <;> simp
  rw [boxChord_start]
  simp [boxRoll, placeAt, G.pointAcross_joinPoint_corner hy, hσ]

/-- A segment is continuous. -/
theorem continuous_visitSegment (x : Γ.SidePoint L.mid L.corner) (i : ℕ) :
    Continuous (G.visitSegment L x i) := by
  have h₁ := (contDiff_squash (n := 0)).continuous
  have h₂ := (contDiff_turning (n := 0)).continuous
  unfold visitSegment
  split_ifs
  · unfold boxChord arch chordRadius
    fun_prop
  · unfold boxRoll placeAt
    fun_prop

/-- A segment ends where the next one starts. -/
theorem visitSegment_succ {x : Γ.SidePoint L.mid L.corner} {i : ℕ}
    (hi : i + 1 ≤ 2 * visitCorners L x) (t : ℝ) :
    G.visitSegment L x i (1, t) = G.visitSegment L x (i + 1) (0, t) := by
  norm_num [visitSegment, Nat.even_add_one]
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos (Even.add_self m), if_neg (by simp [Even.add_self m]),
      show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega]
    exact (boxRoll_start _ t).symm
  · rw [if_neg (by simp), if_pos (by simp), show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, iterate_succ_apply']
    exact boxRoll_end (chord_visit_corner (by omega)) t

/-- The visit on the interval of a segment. -/
theorem visitPath_eq_visitSegment {x : Γ.SidePoint L.mid L.corner} {i : ℕ}
    (hi : i ≤ 2 * visitCorners L x) {θ : ℝ} (hθ : θ ∈ Icc (i : ℝ) (i + 1)) (t : ℝ) :
    G.visitPath L x θ t = G.visitSegment L x i (θ - i, t) := by
  unfold visitPath
  rcases hθ.2.lt_or_eq with h | h
  · rw [(Nat.floor_eq_iff ((Nat.cast_nonneg i).trans hθ.1)).2 ⟨hθ.1, h⟩, min_eq_left hi]
  · have hfloor : ⌊θ⌋₊ = i + 1 := by rw [h, ← Nat.cast_succ, Nat.floor_natCast]
    rw [hfloor]
    rcases Nat.lt_or_ge i (2 * visitCorners L x) with h' | h'
    · rw [min_eq_left h', h]
      push_cast
      rw [sub_self, show (i : ℝ) + 1 - i = 1 by ring]
      exact (visitSegment_succ h' t).symm
    · obtain rfl : i = 2 * visitCorners L x := le_antisymm hi h'
      rw [min_eq_right (Nat.le_succ _)]

/-- Every time of a visit is in a segment. -/
theorem exists_visitSegment {x : Γ.SidePoint L.mid L.corner} {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * visitCorners L x + 1)) :
    ∃ i, i ≤ 2 * visitCorners L x ∧ θ ∈ Icc (i : ℝ) (i + 1) := by
  rcases Nat.lt_or_ge ⌊θ⌋₊ (2 * visitCorners L x) with h | h
  · exact ⟨_, h.le, Nat.floor_le hθ.1, (Nat.lt_floor_add_one θ).le⟩
  · refine ⟨_, le_rfl, (Nat.cast_le.2 h).trans (Nat.floor_le hθ.1), ?_⟩
    push_cast
    exact hθ.2

/-- A visit is continuous in time and offset. -/
theorem continuousOn_visitPath (x : Γ.SidePoint L.mid L.corner) :
    ContinuousOn (fun q : ℝ × ℝ => G.visitPath L x q.1 q.2)
      (Icc (0 : ℝ) (2 * visitCorners L x + 1) ×ˢ univ) := by
  have hlf : LocallyFinite fun i : Fin (2 * visitCorners L x + 1) =>
      Icc ((i : ℕ) : ℝ) ((i : ℕ) + 1) ×ˢ (univ : Set ℝ) := locallyFinite_of_finite _
  refine (hlf.continuousOn_iUnion (g := fun q : ℝ × ℝ => G.visitPath L x q.1 q.2)
    (fun i => isClosed_Icc.prod isClosed_univ) fun i => ?_).mono fun q hq => ?_
  · refine (Continuous.continuousOn (f := fun q : ℝ × ℝ =>
      G.visitSegment L x i (q.1 - ((i : ℕ) : ℝ), q.2)) ((continuous_visitSegment x i).comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd))).congr fun q hq => ?_
    exact visitPath_eq_visitSegment (Nat.lt_succ_iff.1 i.2) hq.1 q.2
  · obtain ⟨i, hi, h⟩ := exists_visitSegment hq.1
    exact mem_iUnion.2 ⟨⟨i, by omega⟩, h, trivial⟩

/-- A visit starts on its sheet, beside its point. -/
theorem visitPath_zero (x : Γ.SidePoint L.mid L.corner) (t : ℝ) :
    G.visitPath L x 0 t =
      (G.pointAcross x - sheetSign x * G.collarWidth L * t, 1, sheetSign x) := by
  rw [visitPath_eq_visitSegment (i := 0) (Nat.zero_le _) (by norm_num) t]
  norm_num [visitSegment, boxChord_start]

/-- A visit backwards. -/
theorem visitPath_reverse {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * visitCorners L x + 1)) (t : ℝ) :
    G.visitPath L (L.chord (L.next^[visitCorners L x] x)) (2 * visitCorners L x + 1 - θ) (-t) =
      G.visitPath L x θ t := by
  obtain ⟨i, hi, hiθ⟩ := exists_visitSegment hθ
  have hcast : ((2 * visitCorners L x - i : ℕ) : ℝ) = 2 * visitCorners L x - i := by
    push_cast [Nat.cast_sub hi]
    ring
  rw [visitPath_eq_visitSegment hi hiθ,
    visitPath_eq_visitSegment (i := 2 * visitCorners L x - i)
      (by rw [visitCorners_reverse hx]; omega)
      (by rw [hcast]; constructor <;> linarith [hiθ.1, hiθ.2]), hcast,
    show 2 * (visitCorners L x : ℝ) + 1 - θ - (2 * visitCorners L x - i) = 1 - (θ - i) by ring]
  simp only [visitSegment]
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos (Even.add_self m), if_pos (show Even (2 * visitCorners L x - (m + m)) from
        ⟨visitCorners L x - m, by omega⟩),
      show (2 * visitCorners L x - (m + m)) / 2 = visitCorners L x - m by omega,
      show (m + m) / 2 = m by omega, iterate_next_reverse x (Nat.sub_le ..),
      show visitCorners L x - (visitCorners L x - m) = m by omega, ← boxChord_chord]
    simp only [L.chord_chord, Prod.neg_mk, neg_neg]
    ring_nf
  · rw [if_neg (show ¬Even (2 * m + 1) by simp),
      if_neg (show ¬Even (2 * visitCorners L x - (2 * m + 1)) from
        Nat.not_even_iff_odd.2 ⟨visitCorners L x - m - 1, by omega⟩),
      show (2 * visitCorners L x - (2 * m + 1)) / 2 = visitCorners L x - (m + 1) by omega,
      show (2 * m + 1) / 2 = m by omega, iterate_next_reverse x (Nat.sub_le ..),
      show visitCorners L x - (visitCorners L x - (m + 1)) = m + 1 by omega, L.chord_chord,
      iterate_succ_apply', PlaquetteCurves.next,
      ← boxRoll_joinPoint (chord_visit_corner (x := x) (m := m) (by omega))]
    simp only [Prod.neg_mk]
    ring_nf

/-- Turns at one vertex meet only as one turn or the turn backwards. -/
theorem boxRoll_eq_cases {y y' : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true)
    (hv : Γ.vert y'.1 = Γ.vert y.1) {q q' : ℝ × ℝ} (ht : q.2 ∈ Icc (-1 : ℝ) 1)
    (ht' : q'.2 ∈ Icc (-1 : ℝ) 1) (h : G.boxRoll L y q = G.boxRoll L y' q') :
    (y' = y ∧ q' = q) ∨ (y' = joinPoint y ∧ q' = -q) := by
  let := Fintype.ofFinite D
  have key : ∀ {z : Γ.SidePoint L.mid L.corner} {p : ℝ × ℝ}, Γ.vert y'.1 = Γ.vert z.1 →
      y'.2.2.1 = z.2.2.1 → p.2 ∈ Icc (-1 : ℝ) 1 → G.boxRoll L z p = G.boxRoll L y' q' →
        y' = z ∧ q' = p := by
    intro z p hz hs hp e
    simp only [boxRoll, Prod.mk.injEq, true_and] at e
    obtain ⟨rfl, htt⟩ := eq_of_placeAt_eq hz hs hp ht' e.1
    exact ⟨rfl, Prod.ext (mul_left_cancel₀
      (neg_ne_zero.2 (by rcases sheetSign_cases z with r | r <;> simp [r])) e.2).symm htt.symm⟩
  by_cases hs : y'.2.2.1 = y.2.2.1
  · exact Or.inl (key hv hs ht h)
  · obtain ⟨hd, -, hs'⟩ := joinPoint_corner hy
    refine Or.inr (key (by rwa [hd]) ?_ ?_ ((boxRoll_joinPoint hy q).trans h))
    · rw [hs']
      revert hs
      cases y'.2.2.1 <;> cases y.2.2.1 <;> simp
    · exact ⟨by simpa using ht.2, by simp only [Prod.snd_neg]; linarith [ht.1]⟩

/-- Chords at one vertex meet only as one chord or the chord backwards. -/
theorem boxChord_eq_cases {x x' : Γ.SidePoint L.mid L.corner} (hv : Γ.vert x'.1 = Γ.vert x.1)
    {q q' : ℝ × ℝ} (ht : q.2 ∈ Icc (-1 : ℝ) 1) (ht' : q'.2 ∈ Icc (-1 : ℝ) 1)
    (h : G.boxChord L x q = G.boxChord L x' q') :
    (x' = x ∧ q' = q) ∨ (x' = L.chord x ∧ q' = -q) := by
  have same : ∀ {z : Γ.SidePoint L.mid L.corner} {p p' : ℝ × ℝ}, p.2 ∈ Icc (-1 : ℝ) 1 →
      p'.2 ∈ Icc (-1 : ℝ) 1 → G.boxChord L z p = G.boxChord L z p' → p' = p := by
    intro z p p' hp hp' e
    simp only [boxChord, Prod.mk.injEq, and_true, add_right_inj] at e
    have hY := mul_left_cancel₀ (two_ne_zero' ℝ)
      ((div_left_inj' (mul_ne_zero three_ne_zero squash_three_pos.ne')).1 e.2)
    obtain ⟨hR, hw⟩ := arch_injective (chordSlope_mul_radius z hp).1
      (chordSlope_mul_radius z hp').1
      (Prod.ext e.1 (strictMono_squash.injective (add_left_cancel hY)))
    simp only [chordRadius, add_right_inj] at hR
    exact Prod.ext hw.symm (mul_left_cancel₀ (mul_ne_zero
      (by rcases sheetSign_cases z with r | r <;> simp [r]) (G.collarWidth_pos L).1.ne') hR).symm
  by_cases hx : x' = x
  · subst hx
    exact Or.inl ⟨rfl, same ht ht' h⟩
  by_cases hxc : x' = L.chord x
  · subst hxc
    exact Or.inr ⟨rfl, same (by constructor <;> simp only [Prod.snd_neg] <;> linarith [ht.1, ht.2])
      ht' ((boxChord_chord x q).trans h)⟩
  exfalso
  let := Fintype.ofFinite D
  simp only [boxChord, Prod.mk.injEq, add_right_inj] at h
  have hY := mul_left_cancel₀ (two_ne_zero' ℝ)
    ((div_left_inj' (mul_ne_zero three_ne_zero squash_three_pos.ne')).1 h.2.1)
  have harch : arch (G.chordMiddle L x) (G.chordRadius L x q.2) (G.chordSlope L x) q.1 =
      arch (G.chordMiddle L x') (G.chordRadius L x' q'.2) (G.chordSlope L x') q'.1 :=
    Prod.ext h.1 (strictMono_squash.injective (add_left_cancel hY))
  have hs : x'.2.2.1 = x.2.2.1 := by
    have := h.2.2
    unfold sheetSign at this
    revert this
    cases x.2.2.1 <;> cases x'.2.2.1 <;> norm_num
  obtain ⟨hg, -, hsep, -⟩ := G.collarGap_spec L
  have hwide : ∀ (z : Γ.SidePoint L.mid L.corner) {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 →
      |(|G.chordRadius L z t| - |(G.pointAcross (L.chord z) - G.pointAcross z) / 2|)| ≤
        G.collarGap L / 8 := fun z t hzt =>
    (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      simpa [chordRadius] using abs_offset_le z hzt (G := G))
  have h₁ := abs_le.1 (hwide x ht)
  have h₂ := abs_le.1 (hwide x' ht')
  obtain ⟨-, hK⟩ := chordSlope_mul_radius x ht (G := G)
  obtain ⟨-, hK'⟩ := chordSlope_mul_radius x' ht' (G := G)
  have h2g : 2 < G.collarDepth L * (G.collarGap L / 2) := by
    rw [collarDepth]; field_simp; norm_num
  rcases G.chord_spans L hsep hv hs hx hxc with hd | hd | hd
  · exact arch_ne_of_disjoint (by simp only [chordMiddle]; linarith) harch
  · exact arch_ne_of_nested hK hK' (half_pos hg) h2g (by simp only [chordMiddle]; linarith) harch
  · exact arch_ne_of_nested hK' hK (half_pos hg) h2g
      (by simp only [chordMiddle]; rw [abs_sub_comm]; linarith) harch.symm

/-- A chord lies between the front and a third of the depth, within the middle of the width; it
is at the front only at its ends. -/
theorem boxChord_mem (x : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ} (hw : q.1 ∈ Icc (-√5) √5)
    (ht : q.2 ∈ Icc (-1 : ℝ) 1) :
    |(G.boxChord L x q).1| < 29 / 16 ∧ (G.boxChord L x q).2.1 ∈ Icc (1 / 3 : ℝ) 1 ∧
      |(G.boxChord L x q).2.2| = 1 ∧ ((G.boxChord L x q).2.1 = 1 → q.1 = √5 ∨ q.1 = -√5) := by
  let := Fintype.ofFinite D
  have hg := (G.collarGap_spec L).2.1
  have hX := abs_le.1 (abs_arch_fst_sub_le (G.chordMiddle L x) (G.chordRadius L x q.2)
    (G.chordSlope L x) q.1)
  have hxa := G.pointAcross_mem x
  have hxb := G.pointAcross_mem (L.chord x)
  have hR : |G.chordRadius L x q.2| ≤
      |(G.pointAcross (L.chord x) - G.pointAcross x) / 2| + G.collarGap L / 8 := by
    unfold chordRadius
    linarith [abs_add_le ((G.pointAcross (L.chord x) - G.pointAcross x) / 2)
      (sheetSign x * G.collarWidth L * q.2), abs_offset_le x ht (G := G)]
  have h5 : q.1 ^ 2 ≤ 5 := by
    have := sq_le_sq' hw.1 hw.2
    rwa [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at this
  have hY := arch_snd_le (m := G.chordMiddle L x) (w := q.1)
    (chordSlope_mul_radius x ht (G := G)).1.le
  have h3 := squash_three_pos
  set Y := (arch (G.chordMiddle L x) (G.chordRadius L x q.2) (G.chordSlope L x) q.1).2
  have hS := strictMono_squash.monotone (show Y ≤ 3 by linarith)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, fun h1 => ?_⟩
  · rw [abs_lt]
    rcases abs_cases ((G.pointAcross (L.chord x) - G.pointAcross x) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] at hR <;> unfold chordMiddle at hX <;> constructor <;>
      simp only [boxChord, chordMiddle] <;> linarith [hxa.1, hxa.2, hxb.1, hxb.2]
  · have : 0 ≤ 2 * (1 + squash Y) / (3 * (1 + squash 3)) := by
      have := (squash_mem_Ioo Y).1
      exact div_nonneg (by linarith) (by linarith)
    simp only [boxChord]
    linarith
  · have : 2 * (1 + squash Y) / (3 * (1 + squash 3)) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    simp only [boxChord]
    linarith
  · simpa [boxChord] using abs_sheetSign_eq x
  · have e : squash Y = squash 3 := by
      simp only [boxChord] at h1
      field_simp at h1
      linarith
    have hY3 := strictMono_squash.injective e
    have : q.1 ^ 2 = √5 ^ 2 := by
      rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
where
  abs_sheetSign_eq (x : Γ.SidePoint L.mid L.corner) : |sheetSign x| = 1 := by
    rcases sheetSign_cases x with e | e <;> simp [e]

/-- A turn crosses the front away from the legs. -/
theorem boxRoll_mem {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) {q : ℝ × ℝ}
    (ha : q.1 ∈ Icc (-1 : ℝ) 1) (ht : q.2 ∈ Icc (-1 : ℝ) 1) :
    |(G.boxRoll L y q).1| < 29 / 16 ∧ |(G.boxRoll L y q).2.2| ≤ 1 ∧
      ∀ d, Γ.vert d = Γ.vert y.1 → 1 / 4 < |(G.boxRoll L y q).1 - legPosition Γ G.base d| := by
  let := Fintype.ofFinite D
  obtain ⟨hg, hg', -, hfar, -⟩ := G.collarGap_spec L
  have ho := abs_le.1 (abs_offset_le y ht (G := G))
  have hp := G.pointAcross_mem y
  refine ⟨?_, ?_, fun d hd => ?_⟩
  · rw [abs_lt]
    constructor <;> simp only [boxRoll, placeAt] <;> linarith [hp.1, hp.2]
  · rcases sheetSign_cases y with e | e <;> simp [boxRoll, e, abs_le.2 ha]
  · have h := hfar y d hy hd
    rw [lt_abs]
    simp only [boxRoll, placeAt]
    rcases le_abs.1 h with h' | h'
    · left; linarith
    · right; linarith

/-- Where a time of a visit is: on a turn, or inside a chord or at a free end of the visit. -/
theorem visitPath_cases {x : Γ.SidePoint L.mid L.corner} {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * visitCorners L x + 1)) (t : ℝ) :
    (∃ m < visitCorners L x, ∃ a ∈ Icc (-1 : ℝ) 1, θ = 2 * m + 1 + (a + 1) / 2 ∧
      G.visitPath L x θ t = G.boxRoll L (L.chord (L.next^[m] x)) (a, t)) ∨
    ∃ m ≤ visitCorners L x, ∃ w ∈ Icc (-√5) √5, θ = 2 * m + (w / √5 + 1) / 2 ∧
      (w = -√5 → m = 0) ∧ (w = √5 → m = visitCorners L x) ∧
      G.visitPath L x θ t = G.boxChord L (L.next^[m] x) (w, t) := by
  have h5 : 0 < √5 := sqrt_pos.2 (by norm_num)
  by_cases hroll : ∃ m < visitCorners L x, θ ∈ Icc (2 * m + 1 : ℝ) (2 * m + 2)
  · obtain ⟨m, hm, h₁, h₂⟩ := hroll
    refine Or.inl ⟨m, hm, 2 * (θ - (2 * m + 1)) - 1, ⟨by linarith, by linarith⟩, by ring, ?_⟩
    rw [visitPath_eq_visitSegment (i := 2 * m + 1) (by omega)
      (by push_cast; exact ⟨h₁, by linarith⟩), visitSegment, if_neg (by simp),
      show (2 * m + 1) / 2 = m by omega]
    push_cast
    rfl
  · obtain ⟨i, hi, h₁, h₂⟩ := exists_visitSegment hθ
    rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    swap
    · push_cast at h₁ h₂
      exact absurd ⟨m, by omega, h₁, by linarith⟩ hroll
    push_cast at h₁ h₂
    refine Or.inr ⟨m, by omega, √5 * (2 * (θ - (m + m)) - 1),
      ⟨by nlinarith, by nlinarith⟩, ?_, fun hw => ?_, fun hw => ?_, ?_⟩
    · field_simp
      ring
    · by_contra hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hθ' : θ = 2 * ((j : ℝ) + 1) := by
        have := mul_left_cancel₀ h5.ne' (hw.trans (mul_neg_one _).symm)
        push_cast at this
        linarith
      exact hroll ⟨j, by omega, by linarith, by linarith⟩
    · by_contra hm
      have hθ' : θ = 2 * (m : ℝ) + 1 := by
        have := mul_left_cancel₀ h5.ne' (hw.trans (mul_one _).symm)
        linarith
      exact hroll ⟨m, by omega, by linarith, by linarith⟩
    · rw [visitPath_eq_visitSegment (i := m + m) (by omega) (by push_cast; exact ⟨h₁, h₂⟩),
        visitSegment, if_pos (Even.add_self m), show (m + m) / 2 = m by omega]
      push_cast
      rfl

/-- A visit stays on the two faces of the sheets and on the front, in the middle of the width,
and comes to the legs of the front at its two free ends alone. -/
theorem visitPath_mem_boundary {x : Γ.SidePoint L.mid L.corner} {θ t : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * visitCorners L x + 1)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    (G.visitPath L x θ t).2.1 ∈ Icc (1 / 3 : ℝ) 1 ∧ |(G.visitPath L x θ t).2.2| ≤ 1 ∧
      (|(G.visitPath L x θ t).2.2| = 1 ∨ (G.visitPath L x θ t).2.1 = 1) ∧
      |(G.visitPath L x θ t).1| < 29 / 16 ∧
      ((G.visitPath L x θ t).2.1 = 1 →
        (∃ d, Γ.vert d = Γ.vert x.1 ∧
          |(G.visitPath L x θ t).1 - legPosition Γ G.base d| ≤ 1 / 4) →
        θ = 0 ∨ θ = 2 * visitCorners L x + 1) := by
  rcases visitPath_cases (G := G) hθ t with ⟨m, hm, a, ha, -, e⟩ |
    ⟨m, hm, w, hw, hθm, hw₀, hw₁, e⟩ <;> rw [e]
  · obtain ⟨h₁, h₂, h₃⟩ := boxRoll_mem (G := G) (chord_visit_corner hm) (q := (a, t)) ha ht
    refine ⟨by norm_num [boxRoll], h₂, Or.inr rfl, h₁, ?_⟩
    rintro - ⟨d, hd, hle⟩
    exact absurd hle (h₃ d (hd.trans (by rw [L.chord_vert, vert_iterate_next x m hm.le]))).not_ge
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := boxChord_mem (G := G) (L.next^[m] x) (q := (w, t)) hw ht
    refine ⟨h₂, h₃.le, Or.inl h₃, h₁, fun h _ => ?_⟩
    have h5 : √5 ≠ 0 := by positivity
    rcases h₄ h with r | r <;> dsimp only at r <;> subst r
    · right
      rw [hθm, hw₁ rfl, div_self h5]
      ring
    · left
      rw [hθm, hw₀ rfl, neg_div, div_self h5]
      simp

/-- Two visits at one vertex meet only as one visit or as the visit backwards. -/
theorem visitPath_eq_cases {x x' : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (hx' : x'.2.1 = false) (hv : Γ.vert x'.1 = Γ.vert x.1) {θ θ' t t' : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * visitCorners L x + 1))
    (hθ' : θ' ∈ Icc (0 : ℝ) (2 * visitCorners L x' + 1)) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) (h : G.visitPath L x θ t = G.visitPath L x' θ' t') :
    (x' = x ∧ θ' = θ ∧ t' = t) ∨
      (x' = L.chord (L.next^[visitCorners L x] x) ∧ θ' = 2 * visitCorners L x + 1 - θ ∧
        t' = -t) := by
  have hy : (L.chord (L.next^[visitCorners L x] x)).2.1 = false := chord_visit_mid hx
  have hlen := visitCorners_reverse hx
  -- a point of the visit backwards
  have back : ∀ {j m' : ℕ}, j ≤ visitCorners L x → m' ≤ visitCorners L x' →
      L.next^[m'] x' = L.chord (L.next^[j] x) →
        x' = L.chord (L.next^[visitCorners L x] x) ∧ m' = visitCorners L x - j := by
    intro j m' hj hm' e
    refine iterate_next_inj hy hx' (by omega) hm' ?_
    rw [iterate_next_reverse x (by omega),
      show visitCorners L x - (visitCorners L x - j) = j by omega, e]
  -- a turn and a chord at the front
  have apart : ∀ {z z' : Γ.SidePoint L.mid L.corner} {m m' : ℕ}, z.2.1 = false →
      Γ.vert z'.1 = Γ.vert z.1 → m ≤ visitCorners L z → m' < visitCorners L z' →
      ∀ {w a s s' : ℝ}, w ∈ Icc (-√5) √5 → (w = -√5 → m = 0) →
        (w = √5 → m = visitCorners L z) → a ∈ Icc (-1 : ℝ) 1 → s ∈ Icc (-1 : ℝ) 1 →
        s' ∈ Icc (-1 : ℝ) 1 →
          G.boxChord L (L.next^[m] z) (w, s) ≠ G.boxRoll L (L.chord (L.next^[m'] z')) (a, s') := by
    intro z z' m m' hz hzv hm hm' w a s s' hw h₀ h₁ ha hs hs' e
    obtain ⟨-, -, -, h₄⟩ := boxChord_mem (G := G) (L.next^[m] z) (q := (w, s)) hw hs
    obtain ⟨-, -, hfar⟩ := boxRoll_mem (G := G) (chord_visit_corner hm') (q := (a, s')) ha hs'
    have hvert : ∀ d, Γ.vert d = Γ.vert z.1 →
        1 / 4 < |(G.boxChord L (L.next^[m] z) (w, s)).1 - legPosition Γ G.base d| := fun d hd => by
      rw [e]
      exact hfar d (hd.trans (by rw [L.chord_vert, vert_iterate_next z' m' hm'.le, hzv]))
    obtain ⟨hg, -, -, -, hnear⟩ := G.collarGap_spec L
    have ho : |sheetSign z * G.collarWidth L * s| ≤ G.collarGap L / 8 := abs_offset_le z hs
    rcases h₄ (by rw [e]; rfl) with r | r <;> dsimp only at r <;> subst r
    · obtain rfl := h₁ rfl
      have hmid := chord_visit_mid hz
      have hvd : Γ.vert (L.chord (L.next^[visitCorners L z] z)).1 = Γ.vert z.1 := by
        rw [L.chord_vert, vert_iterate_next z _ le_rfl]
      have h₂ := hvert _ hvd
      rw [boxChord_end] at h₂
      simp only [placeAt] at h₂
      have h₅ := abs_le.1 (abs_offset_le (G := G) (L.chord (L.next^[visitCorners L z] z)) hs)
      have h₆ := abs_le.1 (show |G.pointAcross (L.chord (L.next^[visitCorners L z] z)) -
          legPosition Γ G.base (L.chord (L.next^[visitCorners L z] z)).1| ≤ 1 / 4 - G.collarGap L by
        linarith [hnear _ hmid])
      rcases lt_abs.1 h₂ with h₇ | h₇ <;> linarith
    · obtain rfl := h₀ rfl
      have h₂ := hvert z.1 rfl
      rw [iterate_zero_apply, boxChord_start] at h₂
      simp only at h₂
      have h₅ := abs_le.1 ho
      have h₆ := abs_le.1 (show |G.pointAcross z - legPosition Γ G.base z.1| ≤
        1 / 4 - G.collarGap L by linarith [hnear z hz])
      rcases lt_abs.1 h₂ with h₇ | h₇ <;> linarith
  rcases visitPath_cases (G := G) hθ t with ⟨m, hm, a, ha, hθm, e⟩ |
      ⟨m, hm, w, hw, hθm, hw₀, hw₁, e⟩ <;>
    rcases visitPath_cases (G := G) hθ' t' with ⟨m', hm', a', ha', hθm', e'⟩ |
      ⟨m', hm', w', hw', hθm', hw₀', hw₁', e'⟩ <;> rw [e, e'] at h
  · have hvy : Γ.vert (L.chord (L.next^[m'] x')).1 = Γ.vert (L.chord (L.next^[m] x)).1 := by
      rw [L.chord_vert, L.chord_vert, vert_iterate_next x' m' hm'.le, vert_iterate_next x m hm.le,
        hv]
    rcases boxRoll_eq_cases (chord_visit_corner hm) hvy ht ht' h with ⟨r, q⟩ | ⟨r, q⟩ <;>
      simp only [Prod.mk.injEq, Prod.neg_mk] at q <;> obtain ⟨rfl, rfl⟩ := q
    · obtain ⟨rfl, rfl⟩ := iterate_next_inj hx hx' hm.le hm'.le (L.chord.injective r)
      exact Or.inl ⟨rfl, hθm'.trans hθm.symm, rfl⟩
    · obtain ⟨rfl, rfl⟩ := back (j := m + 1) hm hm'.le (by
        rw [iterate_succ_apply', PlaquetteCurves.next, ← r, L.chord_chord])
      refine Or.inr ⟨rfl, ?_, rfl⟩
      rw [hθm', hθm, Nat.cast_sub hm]
      push_cast
      ring
  · exact absurd h.symm (apart hx' hv.symm hm' hm hw' hw₀' hw₁' ha ht' ht)
  · exact absurd h (apart hx hv hm hm' hw hw₀ hw₁ ha' ht ht')
  · have hvy : Γ.vert (L.next^[m'] x').1 = Γ.vert (L.next^[m] x).1 := by
      rw [vert_iterate_next x' m' hm', vert_iterate_next x m hm, hv]
    rcases boxChord_eq_cases hvy ht ht' h with ⟨r, q⟩ | ⟨r, q⟩ <;>
      simp only [Prod.mk.injEq, Prod.neg_mk] at q <;> obtain ⟨rfl, rfl⟩ := q
    · obtain ⟨rfl, rfl⟩ := iterate_next_inj hx hx' hm hm' r
      exact Or.inl ⟨rfl, hθm'.trans hθm.symm, rfl⟩
    · obtain ⟨rfl, rfl⟩ := back hm hm' r
      refine Or.inr ⟨rfl, ?_, rfl⟩
      rw [hθm', hθm, Nat.cast_sub hm]
      ring

/-- A moved place of a point is away from the sides of the mouths. -/
theorem placeAt_away (z : Γ.SidePoint L.mid L.corner) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∀ pos ∈ ({-1, 0, 1} : Set ℝ),
      |G.placeAt L z t - pos| ≤ 3 / 16 ∨ 1 / 4 ≤ |G.placeAt L z t - pos| := by
  let := Fintype.ofFinite D
  intro pos hpos
  obtain ⟨hg, hg', -, hfar, -⟩ := G.collarGap_spec L
  have ho := abs_le.1 (abs_offset_le z ht (G := G))
  rcases Bool.eq_false_or_eq_true z.2.1 with hz | hz
  · obtain ⟨d, hd, rfl⟩ : ∃ d, Γ.vert d = Γ.vert z.1 ∧ legPosition Γ G.base d = pos := by
      have hb := G.vert_base (Γ.vert z.1)
      have n₁ := L.trivalent.rot_ne (G.base (Γ.vert z.1))
      have n₂ := L.trivalent.rot_rot_ne (G.base (Γ.vert z.1))
      rcases hpos with rfl | rfl | rfl
      · refine ⟨Γ.rot (Γ.rot (G.base (Γ.vert z.1))), ?_, ?_⟩
        · rw [Γ.vert_rot_apply, Γ.vert_rot_apply, hb]
        · rw [legPosition, Γ.vert_rot_apply, Γ.vert_rot_apply, hb, if_neg n₂,
            if_neg fun e => n₁ (Γ.rot.injective e)]
      · refine ⟨Γ.rot (G.base (Γ.vert z.1)), ?_, ?_⟩
        · rw [Γ.vert_rot_apply, hb]
        · rw [legPosition, Γ.vert_rot_apply, hb, if_neg n₁, if_pos rfl]
      · exact ⟨G.base (Γ.vert z.1), hb, by rw [legPosition, hb, if_pos rfl]⟩
    right
    rw [le_abs]
    simp only [placeAt]
    rcases le_abs.1 (hfar z d hz hd) with h | h
    · left; linarith
    · right; linarith
  · have hp := abs_lt.1 (G.abs_pointAcross_sub_lt hz)
    simp only [placeAt]
    rcases legPosition_mem_three (Γ := Γ) G.base z.1 with e | e | e <;>
      rcases hpos with rfl | rfl | rfl <;> rw [e] at hp <;>
      first
        | (left; rw [abs_le]; constructor <;> linarith)
        | (right; rw [le_abs]; left; linarith)
        | (right; rw [le_abs]; right; linarith)

/-- The coordinates of the bodies carry a chord to the loop on the collar. -/
theorem bodyPoint_boxChord (x : Γ.SidePoint L.mid L.corner) {h w t : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Icc (-√5) √5) (ht : t ∈ Icc (-1 : ℝ) 1) :
    bodyPoint h (G.boxChord L x (w, t)) = G.chordCoord L x (w, h, t) := by
  obtain ⟨hX, ⟨hv, -⟩, -, -⟩ := boxChord_mem (G := G) x (q := (w, t)) hw ht
  have h3 := squash_three_pos
  have hζ : bodyRise h (sheetSign x) = 1 + squash 3 ∧
      bodyHeight h (sheetSign x) = sheetSign x * h := by
    obtain ⟨h₁, h₂⟩ := bodyHeight_one hh
    rcases sheetSign_cases x with e | e <;> rw [e]
    · exact ⟨bodyRise_one.1, by rw [h₁, one_mul]⟩
    · exact ⟨bodyRise_one.2, by rw [h₂, neg_one_mul]⟩
  have hacross : bodyAcross h (G.boxChord L x (w, t)).2.1 (G.boxChord L x (w, t)).1 =
      (G.boxChord L x (w, t)).1 := by
    refine bodyAcross_eq_self h hX.le ?_
    by_cases hmid : w ∈ Ioo (-1 : ℝ) 1
    · left
      have hY := arch_snd_lt (m := G.chordMiddle L x)
        (chordSlope_mul_radius x ht (G := G)).1.le hmid
      set Y := (arch (G.chordMiddle L x) (G.chordRadius L x t) (G.chordSlope L x) w).2 with hYdef
      have e₁ : squash (-1) = -(1 / 2) := by
        rw [squash_neg, squash, arctan_one]
        field_simp
        norm_num
      have hs : squash Y ≤ -(1 / 2) := e₁ ▸ strictMono_squash.monotone hY.le
      have hs3 : 0 ≤ squash 3 := squash_zero ▸ strictMono_squash.monotone (by norm_num)
      have : 2 * (1 + squash Y) / (3 * (1 + squash 3)) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      simp only [boxChord, ← hYdef]
      linarith
    · right
      intro pos hpos
      rcases not_and_or.1 hmid with h₁ | h₁
      · have e : (G.boxChord L x (w, t)).1 = G.placeAt L x (-t) := by
          simp only [boxChord, arch_of_le (not_lt.1 h₁), chordMiddle, chordRadius, placeAt]
          ring
        rw [e]
        exact placeAt_away x ⟨by linarith [ht.2], by linarith [ht.1]⟩ pos hpos
      · have e : (G.boxChord L x (w, t)).1 = G.placeAt L (L.chord x) t := by
          have hs : sheetSign (L.chord x) = sheetSign x := by
            simp only [sheetSign, L.chord_sheet]
          simp only [boxChord, arch_of_ge (not_lt.1 h₁), chordMiddle, chordRadius, placeAt, hs]
          ring
        rw [e]
        exact placeAt_away _ ht pos hpos
  refine Prod.ext hacross (Prod.ext ?_ hζ.2)
  change bodyAlong h (bodyRise h (sheetSign x)) (G.boxChord L x (w, t)).2.1 = _
  rw [hζ.1, bodyAlong_of_le _ _ hv]
  simp only [boxChord, chordCoord]
  field_simp
  ring

/-- The coordinates of the bodies carry a turn to the loop on the collar. -/
theorem bodyPoint_boxRoll {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) {h w t : ℝ}
    (hw : rollTime w ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    bodyPoint h (G.boxRoll L y (rollTime w, t)) = G.cornerCoord L y (w, h, t) := by
  obtain ⟨hX, -, -⟩ := boxRoll_mem (G := G) hy (q := (rollTime w, t)) hw ht
  simp only [bodyPoint, boxRoll, cornerCoord, bodyAlong_ends, bodyRise, bodyHeight, neg_mul,
    neg_neg, bodyAcross_eq_self h (x := G.placeAt L y t) hX.le (Or.inr (placeAt_away y ht))]
  rcases sheetSign_cases y with e | e <;> simp [e, roll_neg, squash_neg]

end ThickGraph

end LatticeConjectures.Skein
