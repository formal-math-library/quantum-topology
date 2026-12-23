import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarLoop
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.VisitPath

/-!
# The lines of a collar in the coordinates of the bodies

At a fixed time and offset the collar of a curve runs through the levels of the bodies. Its lines
are those of the chords, of the turns round corners and of the straight parts along the bands, all
of them fixed points of the boxes carried by the coordinates of the bodies.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.IsCollarLine`: the lines.

## Main results

* `LatticeConjectures.Skein.ThickGraph.isCollarLine_chord`,
  `LatticeConjectures.Skein.ThickGraph.isCollarLine_roll`,
  `LatticeConjectures.Skein.ThickGraph.isCollarLine_band`: the three kinds.
* `LatticeConjectures.Skein.ThickGraph.collarLine_cases`: there are no others.
-/

open CombinatorialMapB Set Function Real

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The root of five is more than two. -/
theorem two_lt_sqrt_five : (2 : ℝ) < √5 :=
  lt_sqrt_of_sq_lt (by norm_num)

/-- In the gap the roll takes every parameter from `-√2` to below `√2`, and the band every place
from the start of its straight part to below its end. -/
theorem gap_ends :
    rollTime 2 = -√2 ∧ rollTime (21 / 10) = √2 ∧ bandTime 2 = squash 2 / 4 ∧
      bandTime (21 / 10) = 1 - squash 2 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rollTime_of_le (by norm_num)]
    norm_num
  · rw [rollTime_of_ge (by norm_num)]
    norm_num
  · rw [bandTime_of_le (by norm_num)]
    norm_num
  · rw [bandTime_of_ge (by norm_num)]
    norm_num

/-- A parameter of a roll in its range is taken in the gap. -/
theorem exists_rollTime_eq {v : ℝ} (hv : v ∈ Ico (-√2) √2) :
    ∃ u ∈ Ico (2 : ℝ) (21 / 10), rollTime u = v :=
  intermediate_value_Ico (by norm_num)
    (fun u hu => (contDiffAt_rollTime (n := ⊤)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩).continuousAt.continuousWithinAt)
    (by rwa [gap_ends.1, gap_ends.2.1])

/-- A place on a band in its range is taken in the gap. -/
theorem exists_bandTime_eq {v : ℝ} (hv : v ∈ Ico (squash 2 / 4) (1 - squash 2 / 4)) :
    ∃ u ∈ Ico (2 : ℝ) (21 / 10), bandTime u = v :=
  intermediate_value_Ico (by norm_num) (contDiff_bandTime (n := ⊤)).continuous.continuousOn
    (by rwa [gap_ends.2.2.1, gap_ends.2.2.2])

/-- The values of the squash between those at `2` and at `3`. -/
theorem squash_two_three : squash 0 < squash 2 ∧ squash 2 < squash 3 ∧ squash 3 < 1 :=
  ⟨strictMono_squash (by norm_num), strictMono_squash (by norm_num), (squash_mem_Ioo 3).2⟩

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- A line of the collar of `p` at the offset `t`: the levels at one time. -/
def IsCollarLine (p : P) (t : ℝ) (F : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ θ, ∀ h ∈ bodyLevels, F h = G.collarTube L p (θ, h, t)

/-- The band coordinates of the straight part of a loop that leaves at the middle `y`, at the
place `τ` from that end and the offset `t`. -/
def bandLinePoint (y : Γ.SidePoint L.mid L.corner) (τ t : ℝ) : ℝ × ℝ × ℝ :=
  (if G.tail (Γ.edge y.1) = y.1 then τ else 1 - τ,
    (if G.tail (Γ.edge y.1) = y.1 then -4 else 4) *
      (G.placeAt L y t - legPosition Γ G.base y.1), sheetSign y)

variable {G L}

/-- The band coordinates carry the straight part to the loop along the edge. -/
theorem bandPoint_bandLinePoint {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false)
    {h u τ t : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hu : bandTime u = squash 3 / 4 + τ * (1 - squash 3 / 2)) :
    bandPoint h (G.bandLinePoint L y τ t) = G.edgeCoord L y (u, h, t) := by
  have hζ : bodyRise h (sheetSign y) = 1 + squash 3 ∧
      bodyHeight h (sheetSign y) = sheetSign y * h := by
    obtain ⟨h₁, h₂⟩ := bodyHeight_one hh
    rcases sheetSign_cases y with e | e <;> rw [e]
    · exact ⟨bodyRise_one.1, by rw [h₁, one_mul]⟩
    · exact ⟨bodyRise_one.2, by rw [h₂, neg_one_mul]⟩
  have hleg : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      legTent (σ * (G.placeAt L y t - legPosition Γ G.base y.1)) = 0 := fun σ hσ => by
    refine legTent_eq_zero (Or.inl ?_)
    obtain ⟨h₀, h₁, -, -, hmid⟩ := G.collarGap_spec L
    have ho := abs_lt.1 (abs_offset_lt y ht (G := G))
    have hr : |G.pointAcross y - legPosition Γ G.base y.1| ≤ 1 / 8 := by
      obtain ⟨d, c, top, i⟩ := y
      obtain rfl : c = false := hy
      simp only [pointAcross, Bool.false_eq_true, if_false]
      have h₂ : ((i : ℕ) : ℝ) + 1 ≤
          ((Γ.sidePoints L.mid L.corner d false top : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ i.isLt.le
      have h₃ := (div_le_one (by positivity)).2 h₂
      have h₄ : 0 ≤ ((i : ℕ) + 1 : ℝ) /
          ((Γ.sidePoints L.mid L.corner d false top : ℕ) + 1) := by positivity
      exact abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨r₁, r₂⟩ := abs_le.1 hr
    rw [abs_mul, show |σ| = 1 by rcases hσ with e | e <;> simp [e], one_mul]
    exact abs_le.2 ⟨by simp only [placeAt]; linarith, by simp only [placeAt]; linarith⟩
  simp only [bandPoint, bandLinePoint, edgeCoord, hζ.1, hζ.2, hu]
  split_ifs
  · refine Prod.ext (by simp only; ring) (Prod.ext ?_ rfl)
    simp only
    rw [show -(-4 * (G.placeAt L y t - legPosition Γ G.base y.1)) / 4 =
      1 * (G.placeAt L y t - legPosition Γ G.base y.1) by ring, hleg 1 (Or.inl rfl)]
    ring
  · refine Prod.ext (by simp only; ring) (Prod.ext ?_ rfl)
    simp only
    rw [show -(4 * (G.placeAt L y t - legPosition Γ G.base y.1)) / 4 =
      -1 * (G.placeAt L y t - legPosition Γ G.base y.1) by ring, hleg (-1) (Or.inr rfl)]
    ring

/-- The levels are heights. -/
theorem level_mem {h : ℝ} (hh : h ∈ bodyLevels) : h ∈ Ioo (0 : ℝ) 1 :=
  bodyLevels_subset hh

/-- The offset of a time in the gap after the chord number `k`. -/
theorem gap_time (k : ℤ) {u : ℝ} (hu : u ∈ Ico (2 : ℝ) (21 / 10)) :
    k * (41 / 10) + u - k * (41 / 10) ∈ Ico (2 : ℝ) (21 / 10) := by
  rwa [add_sub_cancel_left]

/-- **The chords are lines**, up to their corners. -/
theorem isCollarLine_chord (p : P) (k : ℤ) {w t : ℝ} (hw : w ∈ Icc (-√5) √5)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    G.IsCollarLine L p t fun h => G.chordPiece L (loopPoint L p k) (w, h, t) := by
  obtain ⟨hs₀, hs₁, -⟩ := squash_two_three
  rw [squash_zero] at hs₀
  have h5 := two_lt_sqrt_five
  have h2 : (1 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have hw5 : w ^ 2 ≤ 5 := by
    have := abs_le.2 hw
    calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      _ ≤ √5 ^ 2 := by gcongr
      _ = 5 := sq_sqrt (by norm_num)
  rcases lt_or_ge |w| 2 with hin | hout
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hin
    refine ⟨k * (41 / 10) + w, fun h _ => ?_⟩
    rw [collarTube_chord p (k := k) (by rw [add_sub_cancel_left]; exact ⟨h₁.le, h₂⟩),
      add_sub_cancel_left]
  have hsq : (4 : ℝ) ≤ w ^ 2 := by rw [← sq_abs]; nlinarith
  have hb₀ : squash 2 ≤ squash (w ^ 2 - 2) := strictMono_squash.monotone (by linarith)
  have hb₁ : squash (w ^ 2 - 2) < 1 := (squash_mem_Ioo _).2
  have hroot : √(6 - w ^ 2) ∈ Icc 1 √2 :=
    ⟨le_sqrt_of_sq_le (by linarith), sqrt_le_sqrt (by linarith)⟩
  rcases le_or_gt 0 w with hpos | hneg
  · rw [abs_of_nonneg hpos] at hout
    obtain ⟨u, hu, e₁, e₂⟩ : ∃ u ∈ Ico (2 : ℝ) (21 / 10),
        ((L.chord (loopPoint L p k)).2.1 = true → rollTime u = -√(6 - w ^ 2)) ∧
        ((L.chord (loopPoint L p k)).2.1 = false → bandTime u = squash (w ^ 2 - 2) / 4) := by
      rcases Bool.eq_false_or_eq_true (L.chord (loopPoint L p k)).2.1 with hc | hc
      · obtain ⟨u, hu, e⟩ := exists_rollTime_eq (v := -√(6 - w ^ 2))
          ⟨by linarith [hroot.2], by linarith [hroot.1]⟩
        exact ⟨u, hu, fun _ => e, fun h => absurd (h.symm.trans hc) Bool.false_ne_true⟩
      · obtain ⟨u, hu, e⟩ := exists_bandTime_eq (v := squash (w ^ 2 - 2) / 4)
          ⟨by linarith, by linarith⟩
        exact ⟨u, hu, fun h => absurd (hc.symm.trans h) Bool.false_ne_true, fun _ => e⟩
    refine ⟨k * (41 / 10) + u, fun h hh => ?_⟩
    rw [collarTube_gap p (k := k) (gap_time k hu), add_sub_cancel_left]
    exact (gapPiece_eq_chordPiece_start _ ⟨by linarith, hw.2⟩
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ (level_mem hh) ht e₁ e₂).symm
  · rw [abs_of_neg hneg] at hout
    -- the upper ends of the ranges are the middle of the next chord
    rcases hout.eq_or_lt with h2' | h2'
    · obtain rfl : w = -2 := by linarith
      refine ⟨k * (41 / 10) + -2, fun h _ => ?_⟩
      rw [collarTube_chord p (k := k) (by rw [add_sub_cancel_left]; constructor <;> norm_num),
        add_sub_cancel_left]
    have hsq' : (4 : ℝ) < w ^ 2 := by nlinarith
    set y := L.chord (loopPoint L p (k - 1)) with hy
    obtain ⟨u, hu, e₁, e₂⟩ : ∃ u ∈ Ico (2 : ℝ) (21 / 10),
        (y.2.1 = true → rollTime u = √(6 - w ^ 2)) ∧
        (y.2.1 = false → bandTime u = 1 - squash (w ^ 2 - 2) / 4) := by
      rcases Bool.eq_false_or_eq_true y.2.1 with hc | hc
      · obtain ⟨u, hu, e⟩ := exists_rollTime_eq (v := √(6 - w ^ 2))
          ⟨by linarith [hroot.1], sqrt_lt_sqrt (by linarith) (by linarith)⟩
        exact ⟨u, hu, fun _ => e, fun h => absurd (h.symm.trans hc) Bool.false_ne_true⟩
      · have hlt : squash 2 < squash (w ^ 2 - 2) := strictMono_squash (by linarith)
        obtain ⟨u, hu, e⟩ := exists_bandTime_eq (v := 1 - squash (w ^ 2 - 2) / 4)
          ⟨by linarith, by linarith⟩
        exact ⟨u, hu, fun h => absurd (hc.symm.trans h) Bool.false_ne_true, fun _ => e⟩
    refine ⟨(k - 1 : ℤ) * (41 / 10) + u, fun h hh => ?_⟩
    rw [collarTube_gap p (k := k - 1) (gap_time _ hu), add_sub_cancel_left,
      gapPiece_eq_chordPiece_end _ ⟨hw.1, by linarith⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        (level_mem hh) ht e₁ e₂, hy, joinPoint_chord_loopPoint, sub_add_cancel]

/-- **The turns round corners are lines.** -/
theorem isCollarLine_roll (p : P) (k : ℤ) (hc : (L.chord (loopPoint L p k)).2.1 = true) {a t : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    G.IsCollarLine L p t fun h => G.vertexMap (Γ.vert (L.chord (loopPoint L p k)).1)
      (bodyPoint h (G.boxRoll L (L.chord (loopPoint L p k)) (a, t))) := by
  have h2 : (1 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨u, hu, rfl⟩ := exists_rollTime_eq (v := a) ⟨by linarith [ha.1], by linarith [ha.2]⟩
  refine ⟨k * (41 / 10) + u, fun h _ => ?_⟩
  dsimp only
  rw [collarTube_gap p (k := k) (gap_time k hu), add_sub_cancel_left, gapPiece, if_pos hc,
    bodyPoint_boxRoll hc ha (Ioo_subset_Icc_self ht)]

/-- **The straight parts along the bands are lines.** -/
theorem isCollarLine_band (p : P) (k : ℤ) (hc : (L.chord (loopPoint L p k)).2.1 = false) {τ t : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    G.IsCollarLine L p t fun h => G.bandMap (Γ.edge (L.chord (loopPoint L p k)).1)
      (bandPoint h (G.bandLinePoint L (L.chord (loopPoint L p k)) τ t)) := by
  obtain ⟨hs₀, hs₁, hs₂⟩ := squash_two_three
  obtain ⟨u, hu, e⟩ := exists_bandTime_eq (v := squash 3 / 4 + τ * (1 - squash 3 / 2))
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  refine ⟨k * (41 / 10) + u, fun h hh => ?_⟩
  dsimp only
  rw [collarTube_gap p (k := k) (gap_time k hu), add_sub_cancel_left, gapPiece,
    if_neg (by simp [hc]), bandPoint_bandLinePoint hc (level_mem hh) ht e]

/-- **There are no other lines.** -/
theorem collarLine_cases (p : P) (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (∃ k, ∃ w ∈ Icc (-√5) √5, ∀ h ∈ bodyLevels,
        G.collarTube L p (θ, h, t) = G.chordPiece L (loopPoint L p k) (w, h, t)) ∨
      (∃ k, (L.chord (loopPoint L p k)).2.1 = true ∧ ∃ a ∈ Icc (-1 : ℝ) 1, ∀ h ∈ bodyLevels,
        G.collarTube L p (θ, h, t) = G.vertexMap (Γ.vert (L.chord (loopPoint L p k)).1)
          (bodyPoint h (G.boxRoll L (L.chord (loopPoint L p k)) (a, t)))) ∨
      ∃ k, (L.chord (loopPoint L p k)).2.1 = false ∧ ∃ τ ∈ Icc (0 : ℝ) 1, ∀ h ∈ bodyLevels,
        G.collarTube L p (θ, h, t) = G.bandMap (Γ.edge (L.chord (loopPoint L p k)).1)
          (bandPoint h (G.bandLinePoint L (L.chord (loopPoint L p k)) τ t)) := by
  obtain ⟨hlo, hhi⟩ := loopOffset_mem θ
  set k := loopIndex θ
  set u := loopOffset θ with hu
  have hθ : θ - k * (41 / 10) = u := rfl
  have h5 := two_lt_sqrt_five
  rcases lt_or_ge u 2 with hlt | hge
  · refine Or.inl ⟨k, u, ⟨by linarith, by linarith⟩, fun h _ => ?_⟩
    rw [collarTube_chord p (k := k) (hθ ▸ ⟨hlo, hlt⟩), hθ]
  have hwin : u ∈ window := ⟨by linarith, by linarith⟩
  have hgap : ∀ h, G.collarTube L p (θ, h, t) =
      G.gapPiece L (L.chord (loopPoint L p k)) (u, h, t) := fun h => by
    rw [collarTube_gap p (k := k) (hθ ▸ ⟨hge, hhi⟩), hθ]
  rcases Bool.eq_false_or_eq_true (L.chord (loopPoint L p k)).2.1 with hc | hc
  · have h₀ : -√2 ≤ rollTime u := gap_ends.1 ▸
      strictMonoOn_rollTime.monotoneOn ⟨by norm_num, by norm_num⟩ hwin hge
    have h₁ : rollTime u ≤ √2 := gap_ends.2.1 ▸
      strictMonoOn_rollTime.monotoneOn hwin ⟨by norm_num, by norm_num⟩ hhi.le
    have hv : rollTime u ^ 2 ≤ 2 := by
      have := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith
    have hw : ∀ {v : ℝ}, 1 ≤ v → v ^ 2 ≤ 2 → √(6 - v ^ 2) ∈ Icc (1 : ℝ) √5 ∧
        √(6 - √(6 - v ^ 2) ^ 2) = v := fun {v} h h' => by
      refine ⟨⟨le_sqrt_of_sq_le (by linarith), sqrt_le_sqrt (by nlinarith)⟩, ?_⟩
      rw [sq_sqrt (by linarith), sub_sub_cancel, sqrt_sq (by linarith)]
    rcases le_or_gt (rollTime u) (-1) with hv₀ | hv₀
    · obtain ⟨hwmem, hw'⟩ := hw (v := -rollTime u) (by linarith) (by linarith [neg_sq (rollTime u)])
      refine Or.inl ⟨k, _, ⟨by linarith [hwmem.1], hwmem.2⟩, fun h hh => ?_⟩
      rw [hgap]
      exact gapPiece_eq_chordPiece_start _ hwmem hwin (level_mem hh) ht
        (fun _ => by rw [hw', neg_neg]) fun h' => absurd (h'.symm.trans hc) Bool.false_ne_true
    rcases le_or_gt (rollTime u) 1 with hv₁ | hv₁
    · refine Or.inr (Or.inl ⟨k, hc, rollTime u, ⟨hv₀.le, hv₁⟩, fun h _ => ?_⟩)
      rw [hgap, gapPiece, if_pos hc,
        bodyPoint_boxRoll hc ⟨hv₀.le, hv₁⟩ (Ioo_subset_Icc_self ht)]
    · obtain ⟨hwmem, hw'⟩ := hw (v := rollTime u) hv₁.le hv
      refine Or.inl ⟨k + 1, -√(6 - rollTime u ^ 2),
        ⟨by linarith [hwmem.2], by linarith [hwmem.1]⟩, fun h hh => ?_⟩
      rw [hgap, ← joinPoint_chord_loopPoint]
      exact gapPiece_eq_chordPiece_end _ ⟨by linarith [hwmem.2], by linarith [hwmem.1]⟩ hwin
        (level_mem hh) ht (fun _ => by rw [neg_sq, hw']) fun h' =>
          absurd (h'.symm.trans hc) Bool.false_ne_true
  · obtain ⟨hs₀, hs₁, hs₂⟩ := squash_two_three
    rw [squash_zero] at hs₀
    have h₀ : squash 2 / 4 ≤ bandTime u := gap_ends.2.2.1 ▸
      strictMonoOn_bandTime.monotoneOn ⟨by norm_num, by norm_num⟩ hwin hge
    have h₁ : bandTime u ≤ 1 - squash 2 / 4 := gap_ends.2.2.2 ▸
      strictMonoOn_bandTime.monotoneOn hwin ⟨by norm_num, by norm_num⟩ hhi.le
    have hw : ∀ {B : ℝ}, squash 2 / 4 ≤ B → B ≤ squash 3 / 4 →
        ∃ w ∈ Icc (1 : ℝ) √5, squash (w ^ 2 - 2) / 4 = B := fun {B} h h' => by
      obtain ⟨z, hz, e⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
        continuous_squash.continuousOn (show 4 * B ∈ Icc (squash 2) (squash 3) from
          ⟨by linarith, by linarith⟩)
      refine ⟨√(z + 2), ⟨le_sqrt_of_sq_le (by linarith [hz.1]), sqrt_le_sqrt (by linarith [hz.2])⟩,
        ?_⟩
      rw [sq_sqrt (by linarith [hz.1]), add_sub_cancel_right, e]
      ring
    rcases le_or_gt (bandTime u) (squash 3 / 4) with hv₀ | hv₀
    · obtain ⟨w, hwmem, hw'⟩ := hw h₀ hv₀
      refine Or.inl ⟨k, w, ⟨by linarith [hwmem.1], hwmem.2⟩, fun h hh => ?_⟩
      rw [hgap]
      exact gapPiece_eq_chordPiece_start _ hwmem hwin (level_mem hh) ht
        (fun h' => absurd (hc.symm.trans h') Bool.false_ne_true) fun _ => hw'.symm
    rcases le_or_gt (bandTime u) (1 - squash 3 / 4) with hv₁ | hv₁
    · refine Or.inr (Or.inr ⟨k, hc, (bandTime u - squash 3 / 4) / (1 - squash 3 / 2),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩,
        fun h hh => ?_⟩)
      rw [hgap, gapPiece, if_neg (by simp [hc]),
        bandPoint_bandLinePoint (u := u) hc (level_mem hh) ht
          (by rw [div_mul_cancel₀ _ (by linarith)]; ring)]
    · obtain ⟨w, hwmem, hw'⟩ := hw (B := 1 - bandTime u) (by linarith) (by linarith)
      refine Or.inl ⟨k + 1, -w, ⟨by linarith [hwmem.2], by linarith [hwmem.1]⟩, fun h hh => ?_⟩
      rw [hgap, ← joinPoint_chord_loopPoint]
      exact gapPiece_eq_chordPiece_end _ ⟨by linarith [hwmem.2], by linarith [hwmem.1]⟩ hwin
        (level_mem hh) ht (fun h' => absurd (hc.symm.trans h') Bool.false_ne_true) fun _ => by
          rw [neg_sq]; linarith

end ThickGraph

end LatticeConjectures.Skein
