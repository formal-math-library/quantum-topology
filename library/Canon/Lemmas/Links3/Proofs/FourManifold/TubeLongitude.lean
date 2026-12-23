import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Circles
import Canon.Published3.FourManifold.TubeLongitude

/-!
# Longitudes of the tubes of paired discs

The proof of the disc embedding theorem joins two double points of opposite signs by a tube around a
segment in the second sheet, and uses a framed circle that runs along the tube and back through the
first sheet. Its middle line is a longitude of the tube in the official sense.

## Main results

* `Published3.Links.TubeLongitude.exists_isTubeLongitude`
-/

open Set Metric Complex DiscEmbedding
open DiscEmbedding.PairTube (step)

noncomputable section

namespace Published3.Links.TubeLongitude

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  (P : PairedDiscs J M ι) (k : (ι × ℂ) × (ι × ℂ))

/-- The part of the second disc of a couple near its segment. -/
def nearSegment : Set ℂ :=
  {x | ‖x - k.2.2‖ < P.halfLength + P.radius ∧ |(x - k.2.2).im| < P.radius}

/-- The second sheet of a couple: the second disc near its segment, with its fibres. -/
def secondSheet (p : nearSegment P k × ℂ) : M :=
  P.toFun k.2.1 (p.1, p.2)

/-- The first sheet of a couple: the first disc. -/
def firstSheet (x : closedBall (0 : ℂ) 1) : M :=
  P.toFun k.1.1 (x, 0)

variable {P k} in
/-- The segment lies near itself. -/
theorem add_mem_nearSegment {r : ℝ} (hr : |r| ≤ 1) :
    k.2.2 + ((P.halfLength * r : ℝ) : ℂ) ∈ nearSegment P k := by
  refine ⟨?_, by simpa using P.radius_pos⟩
  rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos P.halfLength_pos]
  nlinarith [P.halfLength_pos, P.radius_pos]

/-- The segment of a couple in the second sheet, from its left end to its right end. -/
def segmentPath : Path (⟨_, add_mem_nearSegment (by simp : |(-1 : ℝ)| ≤ 1)⟩ : nearSegment P k)
    ⟨_, add_mem_nearSegment (by simp : |(1 : ℝ)| ≤ 1)⟩ where
  toFun t := ⟨k.2.2 + ((P.halfLength * (2 * t - 1) : ℝ) : ℂ), add_mem_nearSegment
    (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by norm_num)

/-- The segment is embedded. -/
theorem injective_segmentPath : Function.Injective (segmentPath P k) := fun s t h => by
  have h1 := ofReal_injective (add_left_cancel (congrArg Subtype.val h))
  exact Subtype.ext (by linarith [mul_left_cancel₀ P.halfLength_pos.ne' h1])

/-- The way of the longitude over the segment: it rests at both ends. -/
def segmentTime : Path (0 : unitInterval) 1 where
  toFun t := ⟨(1 + step (3 * t - 3 / 2)) / 2, by
    have := abs_le.1 (PairTube.abs_step_le_one (3 * t - 3 / 2))
    constructor <;> linarith⟩
  continuous_toFun := by
    have := PairTube.contDiff_step.continuous
    fun_prop
  source' := Subtype.ext (by simp [PairTube.step_eq_neg_one (h := -(3 / 2)) (by norm_num)])
  target' := Subtype.ext (by
    have := PairTube.step_eq_one (h := 3 / 2) (by norm_num)
    norm_num [this])

/-- The place on the middle line of the longitude after the time `t`: during the first half of the
time the loop is in the tube, and during the second half it is in the first sheet. -/
def turn (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 3 / 4 * t - 3 / 16 else 5 / 4 * t - 7 / 16

variable {P k} {ε : ℝ}

/-- The middle line of the longitude is that of the loop of the proofs. -/
theorem longitude_line (δ x : ℝ) : P.longitude ε δ k (x, 0) = P.loopMap ε k (x, 0) := by
  simp [PairedDiscs.longitude, PairTube.bandCircle]

/-- The middle line is continuous. -/
theorem continuous_loopMap_line (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples) :
    Continuous fun x : ℝ => P.loopMap ε k (x, 0) :=
  continuous_iff_continuousAt.2 fun x =>
    (interior_subset (P.mem_interior_regularSet_loop hε hεr h x)).1.continuousAt.comp
      (f := fun x : ℝ => ((x : ℂ), (0 : ℂ))) (by fun_prop)

/-- The middle line misses the second sheet. -/
theorem loopMap_line_ne (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples) (x : ℝ)
    (y : nearSegment P k) : P.loopMap ε k (x, 0) ≠ secondSheet P k (y, 0) := by
  obtain ⟨y, hy1, hy2⟩ := y
  have hr : ‖(0 : ℂ)‖ < P.radius := by simpa using P.radius_pos
  have hmem : y ∈ closedBall (0 : ℂ) 1 := by
    simpa using P.add_mem_closedBall_snd h hy1
  intro he
  rcases PairedDiscs.fract_or_near x with ⟨n, hn⟩ | hx
  · rw [P.loopMap_line_tube hε (by linarith) h (n := n) (by linarith)] at he
    set z : ℂ := ((1 / 2 : ℝ) : ℂ) + ((8 * (x - n) : ℝ) : ℂ) * I with hz
    have hzim : |z.im| ≤ 1 := by
      simp only [hz, add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im]
      norm_num
      linarith
    have hsq : z.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hzim
    rcases P.eq_cases_of_tubeCore hε (by linarith) h (hzim.trans one_le_two) hmem hr he
      with ⟨-, -, h3⟩ | ⟨b, h1, h2, -⟩
    · have h4 := congrArg norm h3
      rw [norm_zero, PairedDiscs.norm_tubeFibre hε] at h4
      nlinarith [sq_nonneg z.im]
    · have h3 := (P.rows k h k h).2.2 h1.symm
      have h4 := (abs_im_le_norm _).trans_eq h2
      simp only [sub_im, add_im, PairedDiscs.im_endShift, add_zero] at h3 h4 hy2
      have h5 : |k.1.2.im - k.2.2.im| ≤ |y.im - k.1.2.im| + |y.im - k.2.2.im| := by
        rw [abs_sub_comm y.im k.1.2.im]
        exact abs_sub_le _ _ _
      nlinarith
  · rw [P.loopMap_line_sheet hε (by linarith) h hx] at he
    obtain ⟨h1, h2⟩ := P.loopAxis_outside hε hεr h hx
    rcases P.eq_cases_of_segment h hy1 hy2 hr (mem_closedBall_zero_iff.2 h1.le) hr
      (by rw [add_sub_cancel]; exact he.symm) with ⟨h3, h4, -⟩ | ⟨b, -, h4, -⟩
    · have h5 := (P.rows k h k h).2.2 h3
      have h6 := congrArg Complex.im h4
      simp only [sub_im, add_im, ofReal_im, add_zero, add_sub_cancel] at h5 h6 hy2
      rw [h6] at h5
      linarith [P.radius_pos]
    · have h5 := h2 k h rfl b
      rw [h4, sheetFlip_zero, add_zero, sub_self, norm_zero] at h5
      linarith

/-- **The longitude of a couple.** The middle line of the framed circle of the proofs along the tube
of a couple, run through once, is a longitude of the tube in the official sense: it runs around the
segment in the second sheet and back through the first sheet. -/
theorem exists_isTubeLongitude (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples)
    (δ : ℝ) : ∃ (p : M) (γ : Path p p),
      IsTubeLongitude (secondSheet P k) (segmentPath P k) (firstSheet P k) γ ∧
        ∀ t : unitInterval, γ t = P.longitude ε δ k (turn t, 0) := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hr : ‖(0 : ℂ)‖ < P.radius := by simpa using P.radius_pos
  set L : ℝ → M := fun x => P.loopMap ε k (x, 0) with hL
  have hLc : Continuous L := continuous_loopMap_line hε hεr h
  have hper : L (13 / 16) = L (-(3 / 16)) := by
    have := P.loopMap_add (ε := ε) (k := k) (p := (((-(3 / 16) : ℝ) : ℂ), (0 : ℂ))) (n := 1)
      (mem_circlePeriods.2 ⟨1, by simp⟩)
    have h1 : ((13 / 16 : ℝ) : ℂ) = ((-(3 / 16) : ℝ) : ℂ) + 1 := by norm_num
    simp only [hL, h1]
    exact this
  let γ₁ : Path (L (-(3 / 16))) (L (3 / 16)) :=
    { toFun := fun t => L (3 / 8 * t - 3 / 16)
      continuous_toFun := hLc.comp (by fun_prop)
      source' := congrArg L (by simp)
      target' := congrArg L (by norm_num) }
  let γ₂ : Path (L (3 / 16)) (L (-(3 / 16))) :=
    { toFun := fun t => L (5 / 8 * t + 3 / 16)
      continuous_toFun := hLc.comp (by fun_prop)
      source' := congrArg L (by simp)
      target' := (congrArg L (by norm_num)).trans hper }
  have hγ : ∀ t : unitInterval, γ₁.trans γ₂ t = L (turn t) := fun t => by
    rw [Path.trans_apply, turn]
    split_ifs with ht
    · exact congrArg L (by dsimp only; ring)
    · exact congrArg L (by dsimp only; ring)
  have hend : ∀ b, P.toFun k.2.1 (k.2.2 + endShift P.halfLength b, 0) ∈ range (firstSheet P k) :=
    fun b => by
      have hb := (P.mem_pairs k h b).1
      have hp := P.plumbed _ hb 0 0 hr hr
      have hn := (P.norm_pairs _ hb).1
      simp only [endPair, add_zero, sheetFlip_zero] at hp hn
      exact ⟨⟨_, mem_closedBall_zero_iff.2 (by linarith [P.radius_pos])⟩, hp⟩
  have hfract : ∀ t : unitInterval, Int.fract (5 / 8 * (t : ℝ) + 3 / 16) = 5 / 8 * t + 3 / 16 :=
    fun t => Int.fract_eq_self.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hsheet (t : unitInterval) :
      Int.fract (5 / 8 * (t : ℝ) + 3 / 16) ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
    rw [hfract]
    exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  refine ⟨_, γ₁.trans γ₂, ⟨injective_segmentPath P k, ?_, ?_, ⟨_, γ₁, γ₂, rfl,
    ⟨segmentTime, ⟨fun t => polarPoint (ε * (1 + (3 * t - 3 / 2) ^ 2),
      1 / 2 + (1 - step (3 * t - 3 / 2)) / 4), ?_⟩, fun t => ?_⟩, ?_⟩, fun t x => ?_⟩, fun t => ?_⟩
  · simpa [secondSheet, endShift] using hend false
  · simpa [secondSheet, endShift] using hend true
  · have h1 := PairTube.contDiff_step.continuous
    exact contDiff_polarPoint.continuous.comp (by fun_prop)
  · have h1 : |3 / 8 * (t : ℝ) - 3 / 16 - (0 : ℤ)| < 1 / 4 := by
      rw [Int.cast_zero, sub_zero, abs_lt]
      constructor <;> linarith [t.2.1, t.2.2]
    have h2 : 8 * (3 / 8 * (t : ℝ) - 3 / 16 - (0 : ℤ)) = 3 * t - 3 / 2 := by
      push_cast
      ring
    refine (P.loopMap_line_tube hε h16 h h1).trans ?_
    have h3 : 2 * (segmentTime t : ℝ) - 1 = step (3 * t - 3 / 2) := by
      change 2 * ((1 + step (3 * t - 3 / 2)) / 2) - 1 = _
      ring
    rw [P.tubeMap_zero, h2]
    simp [secondSheet, segmentPath, ← h3]
  · have hc : Continuous (PairTube.loopAxis ε P.halfLength) := continuous_iff_continuousAt.2
      fun x => (PairTube.hasDerivAt_loopAxis ε P.halfLength x).continuousAt
    refine ⟨⟨fun t => ⟨k.1.2 + (PairTube.loopAxis ε P.halfLength
      (Int.fract (5 / 8 * t + 3 / 16)) : ℝ), mem_closedBall_zero_iff.2
        (P.loopAxis_outside hε hεr h (hsheet t)).1.le⟩, ?_⟩, fun t => ?_⟩
    · simp only [hfract]
      fun_prop
    · exact P.loopMap_line_sheet hε h16 h (hsheet t)
  · rw [hγ]
    exact loopMap_line_ne hε hεr h _ x
  · rw [hγ, longitude_line]

end Published3.Links.TubeLongitude
