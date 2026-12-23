/-
The line through the further strands of a model.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Models

/-!
# The line

The further strands of a model, one a turn from the second crossing of the braid on, join up to a
closed line, which gains a whole turn of the meridian when it has run over all of them.  Slanted
a little inside the strands it crosses the braid once, transversally, at that crossing; its
translates in the angle are disjoint from it and cross the braid next to it.

## Main results

* `FloerLinks.Greene.Sporadic.Model.IsLine`: the conditions on the strands, all decidable.
* `Model.IsLine.onLine_lineAngle`: the line stays on the strands, off the hole.
* `Model.IsLine.eq_of_surfacePoint_eq`: translates are one to one up to periods and disjoint.
* `Model.IsLine.mem_braid_iff`: where they meet the braid.
* `modelIX_isLine`, `modelX_isLine`: the two models satisfy the conditions.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped ContDiff

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-- A multiple of a whole turn of less than one turn is zero. -/
theorem eq_zero_of_abs_two_pi_mul_lt {m : ℤ} (h : |2 * Real.pi * m| < 2 * Real.pi) : m = 0 := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h
  have h' : ((|m| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast
    exact lt_of_mul_lt_mul_left (by linarith) Real.two_pi_pos.le
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h')

/-- The points of the surface repeat with the turns of the meridian and of the core. -/
theorem surfacePoint_add_periods (a x : ℝ) (m d : ℤ) :
    surfacePoint (a + 2 * Real.pi * m) (x + d) = surfacePoint a x := by
  have hc : Real.cos (a + 2 * Real.pi * m) = Real.cos a := by
    rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
  refine surfacePoint_eq_iff.2 ⟨?_, hc, d, rfl⟩
  rw [surfaceHeight_add_intCast, surfaceHeight, surfaceHeight, heightFactor_congr hc,
    holeFn_congr hc, mul_comm (2 * Real.pi), Real.sin_add_int_mul_two_pi]

/-- Off the hole the point determines its angle and turns up to periods. -/
theorem exists_periods_of_surfacePoint_eq {a x a' x' : ℝ} (hpos : 0 < holeFn a x)
    (he : surfacePoint a x = surfacePoint a' x') :
    ∃ m d : ℤ, a = a' + 2 * Real.pi * m ∧ x = x' + d := by
  obtain ⟨hh, hc, d, rfl⟩ := surfacePoint_eq_iff.1 he
  rw [holeFn_add_intCast] at hpos
  rw [surfaceHeight_add_intCast, surfaceHeight, surfaceHeight, ← heightFactor_congr hc,
    ← holeFn_congr hc] at hh
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc
    (mul_right_cancel₀ (Real.sqrt_pos.2 (heightFactor_pos a x')).ne'
      (mul_right_cancel₀ (Real.sqrt_pos.2 hpos).ne' hh)))
  exact ⟨m, d, by linarith, rfl⟩

/-! ### Strands that keep apart -/

namespace Scale

variable (S : Scale)

/-- The bands of the two strands keep apart modulo whole turns. -/
def IsSeparate (s s' : Strand) : Prop :=
  S.IsApart s.bottom s.top ⟨s'.bottom, s'.top, s.width + s'.width⟩

/-- The separation of two strands is decided by comparing integers. -/
instance (s s' : Strand) : Decidable (S.IsSeparate s s') := by
  unfold IsSeparate; infer_instance

/-- Angles over separate strands differ modulo whole turns. -/
theorem ne_of_isSeparate {s s' : Strand} (h : S.IsSeparate s s') {x b b' : ℝ}
    (hb : S.Over s x b) (hb' : S.Over s' x b') (m : ℤ) : b ≠ b' + 2 * Real.pi * m := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set k := (s.bottom - s'.bottom - ((s.width + s'.width : ℕ) : ℤ)) / (S.size : ℤ)
  push_cast at h1 h2 h3 h4
  obtain ⟨t0, t1⟩ := blendAt_mem x
  have key : ∀ {u v u' v' : ℝ}, u < v → u' < v' →
      (1 - blendAt x) * u + blendAt x * u' < (1 - blendAt x) * v + blendAt x * v' := by
    intro u v u' v' huv huv'
    rcases t0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have := mul_lt_mul_of_pos_left huv' h0
      have := mul_le_mul_of_nonneg_left huv.le (show 0 ≤ 1 - blendAt x by linarith)
      linarith
  have lo := key
    (S.strictMono_angle (show s'.bottom + s'.width + k * S.size < s.bottom - s.width by linarith))
    (S.strictMono_angle (show s'.top + s'.width + k * S.size < s.top - s.width by linarith))
  have hi := key
    (S.strictMono_angle
      (show s.bottom + s.width < s'.bottom - s'.width + (k + 1) * S.size by linarith))
    (S.strictMono_angle (show s.top + s.width < s'.top - s'.width + (k + 1) * S.size by linarith))
  simp only [S.angle_add] at lo hi
  push_cast at lo hi
  exact ne_of_between (k := k) (by linarith [hb.1, hb'.2]) (by linarith [hb.2, hb'.1]) m

end Scale

namespace Model

variable (M : Model)

/-! ### The strands of the line -/

/-- The strand of the line over the turn `2 + i`. -/
def lineStrand (i : ℤ) : Strand := M.line.getD (i % (M.line.length : ℤ)).toNat ⟨0, 0, 0⟩

/-- The position of the line after `2 + i` turns. -/
def linePlace (i : ℤ) : ℤ :=
  (M.lineStrand i).bottom + i / (M.line.length : ℤ) * M.size

/-- The strand of the braid over the turn `j`. -/
def braidStrand (j : ℕ) : Strand := ⟨(j : ℤ) * M.step, ((j : ℤ) + 1) * M.step, 0⟩

/-- The strands join up to a closed line from the second crossing of the braid, which keeps
apart from itself and from the braid, but for its two ends at that crossing. -/
structure IsLine : Prop where
  /-- There is a strand. -/
  length_pos : 0 < M.line.length
  /-- The braid runs beyond the crossing. -/
  turns_gt : 2 < M.turns
  /-- The strands have some width. -/
  width_pos : ∀ s ∈ M.line, 0 < s.width
  /-- They are in bands at both ends. -/
  inBand : M.LineInBand
  /-- The line starts at the second crossing of the braid. -/
  start : M.linePlace 0 = 2 * M.step
  /-- The strands join up. -/
  joins : ∀ i < M.line.length, (M.lineStrand i).top = M.linePlace (i + 1)
  /-- Different strands keep apart. -/
  apart : ∀ i < M.line.length, ∀ i' < M.line.length, i ≠ i' →
    M.toScale.IsSeparate (M.lineStrand i) (M.lineStrand i')
  /-- They keep apart from the braid, but for the ends. -/
  apart_braid : ∀ i < M.line.length, ∀ j < M.turns,
    i = 0 ∧ j = 2 ∨ i + 1 = M.line.length ∧ j = 1 ∨
      M.toScale.IsSeparate (M.lineStrand i) (M.braidStrand j)
  /-- After the crossing the braid is beyond the line. -/
  after : (M.lineStrand 0).top + (M.lineStrand 0).width < 3 * M.step ∧
    3 * M.step < (M.lineStrand 0).top - (M.lineStrand 0).width + M.size
  /-- Before the crossing the braid is behind the line. -/
  before : let s := M.lineStrand ((M.line.length - 1 : ℕ) : ℤ)
    M.step < s.bottom - s.width - M.size ∧ s.bottom + s.width - 2 * M.size < M.step

/-- The strands repeat after the length of the line. -/
theorem lineStrand_add (i q : ℤ) :
    M.lineStrand (i + q * M.line.length) = M.lineStrand i := by
  rw [lineStrand, lineStrand, Int.add_mul_emod_self_right]

/-- The places of the line gain a whole turn after its length. -/
theorem linePlace_add (hL : 0 < M.line.length) (i q : ℤ) :
    M.linePlace (i + q * M.line.length) = M.linePlace i + q * M.size := by
  rw [linePlace, linePlace, lineStrand_add,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hL.ne')]
  ring

/-- Below the length the strand is one of the line and its place is its start. -/
theorem lineStrand_mem {i : ℕ} (hi : i < M.line.length) :
    M.lineStrand i ∈ M.line ∧ M.linePlace i = (M.lineStrand i).bottom := by
  have h1 : (i : ℤ) % M.line.length = i :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)
  refine ⟨?_, ?_⟩
  · rw [lineStrand, h1, Int.toNat_natCast, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · rw [linePlace, Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hi), zero_mul, add_zero]

/-! ### The slant -/

/-- The room about the middle of a strand at its ends. -/
def margin (s : Strand) : ℝ :=
  min (min (M.toScale.angle (s.bottom + s.width) - M.toScale.angle s.bottom)
      (M.toScale.angle s.bottom - M.toScale.angle (s.bottom - s.width)))
    (min (M.toScale.angle (s.top + s.width) - M.toScale.angle s.top)
      (M.toScale.angle s.top - M.toScale.angle (s.top - s.width)))

/-- The slant of the line: a quarter of the least room of its strands, at most a quarter. -/
def slant : ℝ := (M.line.map M.margin).foldr min 1 / 4

variable {M}

/-- The slant is positive, at most a quarter, and within a quarter of the room of
each strand. -/
theorem IsLine.slant_spec (h : M.IsLine) :
    0 < M.slant ∧ M.slant ≤ 1 / 4 ∧ ∀ s ∈ M.line, 4 * M.slant ≤ M.margin s := by
  have key : ∀ l : List ℝ, (∀ r ∈ l, 0 < r) →
      0 < l.foldr min 1 ∧ l.foldr min 1 ≤ 1 ∧ ∀ r ∈ l, l.foldr min 1 ≤ r := by
    intro l hl
    induction l with
    | nil => simp
    | cons r l ih =>
      obtain ⟨i1, i2, i3⟩ := ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
      refine ⟨lt_min (hl r List.mem_cons_self) i1, (min_le_right _ _).trans i2, fun r' hr' => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (i3 r' hr')
  have hpos : ∀ r ∈ M.line.map M.margin, 0 < r := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    have hw : (0 : ℤ) < s.width := by exact_mod_cast h.width_pos s hs
    have := M.toScale.strictMono_angle (show s.bottom < s.bottom + s.width by linarith)
    have := M.toScale.strictMono_angle (show s.bottom - s.width < s.bottom by linarith)
    have := M.toScale.strictMono_angle (show s.top < s.top + s.width by linarith)
    have := M.toScale.strictMono_angle (show s.top - s.width < s.top by linarith)
    simp only [margin, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨h1, h2, h3⟩ := key _ hpos
  refine ⟨by rw [slant]; linarith, by rw [slant]; linarith, fun s hs => ?_⟩
  have := h3 _ (List.mem_map_of_mem hs)
  rw [slant]
  linarith

/-- Within the room of a strand about its middle an angle is over it. -/
theorem over_of_abs_le {s : Strand} {x e : ℝ} (he : |e| ≤ M.margin s) :
    M.toScale.Over s x (M.toScale.piece s.bottom s.top x + e) := by
  simp only [margin, le_min_iff] at he
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := he
  obtain ⟨e1, e2⟩ := abs_le.1 (le_refl |e|)
  obtain ⟨t0, t1⟩ := blendAt_mem x
  have t1' : 0 ≤ 1 - blendAt x := by linarith
  have := mul_le_mul_of_nonneg_left m1 t1'
  have := mul_le_mul_of_nonneg_left m2 t1'
  have := mul_le_mul_of_nonneg_left m3 t0
  have := mul_le_mul_of_nonneg_left m4 t0
  exact ⟨by rw [Scale.piece]; linarith, by rw [Scale.piece]; linarith⟩

/-- The strands of the line are off the hole. -/
theorem holeFn_pos_of_over (hl : M.LineInBand) {s : Strand} (hs : s ∈ M.line) {x b : ℝ}
    (hb : M.toScale.Over s x b) : 0 < holeFn b x := by
  obtain ⟨hlo, hhi⟩ := hl s hs
  obtain ⟨f0, f1⟩ := And.intro (Int.floor_le x) (Int.lt_floor_add_one x)
  rw [Scale.Over] at hb
  rcases le_or_gt x (⌊x⌋ + 1 / 3) with h1 | h1
  · rw [blendAt_low f0 h1] at hb
    exact M.holeFn_pos_of_inBand hlo (by simpa using hb) x
  rcases le_or_gt ((⌊x⌋ : ℝ) + 2 / 3) x with h2 | h2
  · rw [blendAt_high h2 f1] at hb
    exact M.holeFn_pos_of_inBand hhi (by simpa using hb) x
  refine holeFn_pos_of_cos_nonpos ?_
  rw [show 2 * Real.pi * x = 2 * Real.pi * (x - ⌊x⌋) + ⌊x⌋ * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])

/-! ### The angle of the line -/

variable (M)

/-- The angle of the middle of the line after `i` turns, with the slant made up. -/
def lineLevel (i : ℤ) : ℝ := M.toScale.angle (M.linePlace (i - 2)) + M.slant * (i - 2 : ℤ)

/-- The angle of the slanted line after `x` turns. -/
def lineAngle (x : ℝ) : ℝ :=
  M.lineLevel ⌊x⌋ + blendAt x * (M.lineLevel (⌊x⌋ + 1) - M.lineLevel ⌊x⌋) - M.slant * (x - 2)

/-- Near a whole turn the line is straight. -/
theorem lineAngle_flat {x : ℝ} {i : ℤ} (hx : |x - i| ≤ 1 / 3) :
    M.lineAngle x = M.lineLevel i - M.slant * (x - 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases le_or_gt (i : ℝ) x with hi | hi
  · have hf : ⌊x⌋ = i := Int.floor_eq_iff.2 ⟨hi, by linarith⟩
    rw [lineAngle, hf, blendAt_low hi (by linarith), zero_mul, add_zero]
  · have hf : ⌊x⌋ = i - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [lineAngle, hf, blendAt_high (i := i - 1) (by push_cast; linarith) (by push_cast; linarith),
      sub_add_cancel, one_mul, add_sub_cancel]

/-- The angle of the slanted line is smooth. -/
theorem contDiff_lineAngle : ContDiff ℝ ∞ M.lineAngle := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Int.fract x = 0
  · have e : x = ⌊x⌋ := by rw [Int.fract] at hx; linarith
    have hs : ContDiff ℝ ∞ fun y : ℝ => M.lineLevel ⌊x⌋ - M.slant * (y - 2) := by fun_prop
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1 / 3 by norm_num)] with y hy
    refine M.lineAngle_flat ?_
    rw [← e]
    exact (Metric.mem_ball.1 hy).le
  · have hs : ContDiff ℝ ∞ fun y : ℝ => M.lineLevel ⌊x⌋ +
        Real.smoothTransition (3 * (y - ⌊x⌋) - 1) *
          (M.lineLevel (⌊x⌋ + 1) - M.lineLevel ⌊x⌋) - M.slant * (y - 2) :=
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        contDiff_const)).sub (by fun_prop)
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    have h0 : (⌊x⌋ : ℝ) < x := by
      have := (Int.fract_nonneg x).lt_of_ne (Ne.symm hx)
      rw [Int.fract] at this
      linarith
    filter_upwards [Ioo_mem_nhds h0 (Int.lt_floor_add_one x)] with y hy
    rw [lineAngle, blendAt, Int.fract, Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩]

variable {M}

/-- After all its strands the line gains a whole turn of the meridian. -/
theorem IsLine.lineAngle_add (h : M.IsLine) (x : ℝ) (q : ℤ) :
    M.lineAngle (x + q * M.line.length) = M.lineAngle x + 2 * Real.pi * q := by
  have e : (q : ℝ) * M.line.length = ((q * M.line.length : ℤ) : ℝ) := by push_cast; ring
  have lev : ∀ i : ℤ, M.lineLevel (i + q * M.line.length) =
      M.lineLevel i + 2 * Real.pi * q + M.slant * (q * M.line.length) := fun i => by
    rw [lineLevel, lineLevel, show i + q * (M.line.length : ℤ) - 2 =
      i - 2 + q * M.line.length by ring, M.linePlace_add h.length_pos, M.toScale.angle_add]
    push_cast
    ring
  rw [e, lineAngle, lineAngle, Int.floor_add_intCast, blendAt_add_int, lev,
    show ⌊x⌋ + q * (M.line.length : ℤ) + 1 = ⌊x⌋ + 1 + q * M.line.length by ring, lev]
  push_cast
  ring

/-- Over each turn the line is the middle of a strand, bent by less than the slant. -/
theorem IsLine.exists_lineAngle_eq (h : M.IsLine) (x : ℝ) :
    ∃ r < M.line.length, ∃ q : ℤ, ⌊x⌋ - 2 = r + q * M.line.length ∧ M.lineAngle x =
      M.toScale.piece (M.lineStrand r).bottom (M.lineStrand r).top x + 2 * Real.pi * q +
        M.slant * (blendAt x - Int.fract x) := by
  have hL : (0 : ℤ) < M.line.length := by exact_mod_cast h.length_pos
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (⌊x⌋ - 2) hL.ne')
  have hrL : r < M.line.length := by
    have := Int.emod_lt_of_pos (⌊x⌋ - 2) hL
    omega
  set q := (⌊x⌋ - 2) / (M.line.length : ℤ)
  have e : ⌊x⌋ - 2 = r + q * M.line.length := by
    have := Int.emod_add_ediv_mul (⌊x⌋ - 2) (M.line.length : ℤ)
    rw [hr] at this
    exact this.symm
  refine ⟨r, hrL, q, e, ?_⟩
  rw [lineAngle, lineLevel, lineLevel, e, show ⌊x⌋ + 1 - 2 = (r : ℤ) + 1 + q * M.line.length by
    linarith, M.linePlace_add h.length_pos, M.linePlace_add h.length_pos,
    (M.lineStrand_mem hrL).2, ← h.joins r hrL, M.toScale.angle_add, M.toScale.angle_add,
    Scale.piece, Int.fract]
  have e' := congrArg (Int.cast : ℤ → ℝ) e
  push_cast at e' ⊢
  linear_combination (-M.slant) * e'

/-- A small translate of the line stays over the strands. -/
theorem IsLine.exists_over (h : M.IsLine) (x : ℝ) {lam : ℝ} (hlam : |lam| ≤ M.slant) :
    ∃ r < M.line.length, ∃ q : ℤ, ⌊x⌋ - 2 = r + q * M.line.length ∧
      M.toScale.Over (M.lineStrand r) x (M.lineAngle x + lam - 2 * Real.pi * q) := by
  obtain ⟨r, hr, q, e, ha⟩ := h.exists_lineAngle_eq x
  obtain ⟨hs, -, hm⟩ := h.slant_spec
  refine ⟨r, hr, q, e, ?_⟩
  rw [ha, show ∀ p d : ℝ, p + 2 * Real.pi * q + d + lam - 2 * Real.pi * q = p + (d + lam) from
    fun p d => by ring]
  refine M.over_of_abs_le ((abs_add_le _ _).trans ?_)
  have hb : |blendAt x - Int.fract x| ≤ 1 := by
    obtain ⟨t0, t1⟩ := blendAt_mem x
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]
  have := hm _ (M.lineStrand_mem hr).1
  have := mul_le_mul_of_nonneg_left hb hs.le
  rw [abs_mul, abs_of_pos hs]
  linarith

/-- **The line stays on the strands**, off the hole. -/
theorem IsLine.onLine_lineAngle (h : M.IsLine) (x : ℝ) {lam : ℝ} (hlam : |lam| ≤ M.slant) :
    0 < holeFn (M.lineAngle x + lam) x ∧ M.OnLine (surfacePoint (M.lineAngle x + lam) x) := by
  obtain ⟨r, hr, q, -, ho⟩ := h.exists_over x hlam
  set b := M.lineAngle x + lam - 2 * Real.pi * q with hb
  have e : M.lineAngle x + lam = b + q * (2 * Real.pi) := by rw [hb]; ring
  refine ⟨?_, _, (M.lineStrand_mem hr).1, x, b, ho, ?_⟩
  · rw [holeFn_congr (a' := b) (by rw [e, Real.cos_add_int_mul_two_pi])]
    exact M.holeFn_pos_of_over h.inBand (M.lineStrand_mem hr).1 ho
  · rw [e, mul_comm (q : ℝ)]
    simpa using surfacePoint_add_periods b x q 0

/-- **Small translates of the line are one to one up to periods, and disjoint.** -/
theorem IsLine.eq_of_surfacePoint_eq (h : M.IsLine) {x x' lam lam' : ℝ} (hlam : |lam| ≤ M.slant)
    (hlam' : |lam'| ≤ M.slant)
    (he : surfacePoint (M.lineAngle x + lam) x = surfacePoint (M.lineAngle x' + lam') x') :
    lam = lam' ∧ ∃ k : ℤ, x = x' + k * M.line.length := by
  obtain ⟨m, d, ha, hd⟩ :=
    exists_periods_of_surfacePoint_eq (h.onLine_lineAngle x hlam).1 he
  obtain ⟨r, hr, q, e, ho⟩ := h.exists_over x hlam
  obtain ⟨r', hr', q', e', ho'⟩ := h.exists_over x' hlam'
  have hrr : r = r' := by
    by_contra hne
    have hb : blendAt x = blendAt x' := by rw [hd, blendAt_add_int]
    refine M.toScale.ne_of_isSeparate (h.apart r hr r' hr' hne) ho
      (show M.toScale.Over _ x (M.lineAngle x' + lam' - 2 * Real.pi * q') by
        simpa only [Scale.Over, hb] using ho') (m + q' - q) ?_
    push_cast
    linarith
  subst hrr
  have hk : d = (q - q') * M.line.length := by
    rw [hd, Int.floor_add_intCast] at e
    linarith
  have hxx : x = x' + (q - q' : ℤ) * M.line.length := by rw [hd, hk]; push_cast; ring
  refine ⟨?_, q - q', hxx⟩
  rw [hxx, h.lineAngle_add] at ha
  have hs : M.slant ≤ 1 / 4 := h.slant_spec.2.1
  have h0 : m - (q - q') = 0 := by
    refine eq_zero_of_abs_two_pi_mul_lt ?_
    rw [show 2 * Real.pi * ((m - (q - q') : ℤ) : ℝ) = lam - lam' by push_cast at ha ⊢; linarith]
    exact (abs_sub _ _).trans_lt (by linarith [Real.pi_gt_three])
  rw [sub_eq_zero.1 h0] at ha
  linarith

/-! ### The crossing -/

/-- The braid at its second crossing. -/
theorem braidAngle_two (M : Model) {x : ℝ} (hx : |x - 2| ≤ 1 / 3) :
    braidAngle M.turns M.lift M.period x = M.toScale.angle (2 * M.step) := by
  rw [braidAngle_flat (i := 2) (by exact_mod_cast hx), crossingAngle, Scale.angle, M.end_eq,
    M.slope_eq, Scale.gap]
  push_cast
  rw [mul_div_assoc]

/-- **Near the crossing the line is straight**, with the slope `-slant` against the braid. -/
theorem IsLine.lineAngle_crossing (h : M.IsLine) {x : ℝ} (hx : |x - 2| ≤ 1 / 3) :
    M.lineAngle x = braidAngle M.turns M.lift M.period x - M.slant * (x - 2) := by
  rw [M.lineAngle_flat (i := 2) (by exact_mod_cast hx), braidAngle_two M hx, lineLevel, sub_self,
    h.start]
  simp

/-- A translate by less than a quarter of the slant meets no strand of the braid away from its
crossing. -/
theorem IsLine.avoids_braid (h : M.IsLine) {x lam : ℝ} (hlam : |lam| ≤ M.slant / 4)
    (hne : ∀ k : ℤ, x ≠ 2 + lam / M.slant + k * M.line.length) :
    M.toScale.Avoids (Scale.braidStrands M.turns M.step) (M.lineAngle x + lam) x := by
  obtain ⟨hs0, hs1, hsm⟩ := h.slant_spec
  intro s hs b hb m he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
  rw [List.mem_range] at hj
  obtain ⟨r, hr, q, e, ho⟩ := h.exists_over x (hlam.trans (by linarith))
  rcases h.apart_braid r hr j hj with hjr | hjr | hsep
  case inr.inr =>
    refine M.toScale.ne_of_isSeparate hsep ho (b' := b) hb (m - q) ?_
    push_cast
    linarith
  all_goals
    obtain ⟨hr0, rfl⟩ := hjr
    obtain ⟨r', hr', q', e', ha⟩ := h.exists_lineAngle_eq x
    obtain ⟨rfl, rfl⟩ : r = r' ∧ q = q' := by
      have hq : q = q' := by
        have h0 : ∀ i : ℕ, i < M.line.length → (i : ℤ) / (M.line.length : ℤ) = 0 := fun i hi =>
          Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hi)
        have hL : (M.line.length : ℤ) ≠ 0 := by exact_mod_cast h.length_pos.ne'
        have e1 := congrArg (· / (M.line.length : ℤ)) (e.symm.trans e')
        simpa only [Int.add_mul_ediv_right _ _ hL, h0 r hr, h0 r' hr', zero_add] using e1
      subst hq
      exact ⟨by omega, rfl⟩
    simp only [Scale.Over, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one, sub_zero, add_zero,
      one_add_one_eq_two, Icc_self, mem_singleton_iff, one_mul,
      show (2 : ℤ) + 1 = 3 by norm_num] at hb
    obtain ⟨t0, t1⟩ := blendAt_mem x
    obtain ⟨l1, l2⟩ := abs_le.1 hlam
    have hf0 := Int.fract_nonneg x
    have hf1 := (Int.fract_lt_one x).le
    have ex : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
    have eR := congrArg (Int.cast : ℤ → ℝ) e
    push_cast at eR
    rw [ha] at he
    simp only [Scale.piece] at he
    obtain ⟨hmem, hbot⟩ := M.lineStrand_mem hr
    have hmar := hsm _ hmem
    simp only [margin, le_min_iff] at hmar
  · -- just after the crossing
    subst hr0
    rw [Nat.cast_zero] at hbot hmar he eR
    rw [← hbot, h.start] at he
    obtain ⟨a1, a2⟩ := h.after
    have A1 := M.toScale.strictMono_angle a1
    have A2 := M.toScale.strictMono_angle
      (a2.trans_eq (show _ = (M.lineStrand 0).top - (M.lineStrand 0).width + 1 * (M.size : ℤ) by
        ring))
    rw [M.toScale.angle_add] at A2
    push_cast at A2
    set G := M.toScale.angle (3 * M.step) - M.toScale.angle (M.lineStrand 0).top
    have hG : M.slant ≤ G ∧ G ≤ 2 * Real.pi - 4 * M.slant := ⟨by linarith, by linarith⟩
    have eD : blendAt x * (G - M.slant) + M.slant * Int.fract x - lam =
        2 * Real.pi * ((q - m : ℤ) : ℝ) := by
      subst hb
      push_cast
      linear_combination -he
    have hu := mul_nonneg t0 (show 0 ≤ G - M.slant by linarith [hG.1])
    have hu' := mul_le_of_le_one_left (show 0 ≤ G - M.slant by linarith [hG.1]) t1
    have hv := mul_nonneg hs0.le hf0
    have hv' := mul_le_of_le_one_right hs0.le hf1
    have h0 : blendAt x * (G - M.slant) + M.slant * Int.fract x - lam = 0 := by
      have hz : q - m = 0 := eq_zero_of_abs_two_pi_mul_lt (by
        rw [← eD, abs_lt]; constructor <;> linarith [hG.2, Real.pi_gt_three])
      simpa [hz] using eD
    rcases le_or_gt (Int.fract x) (1 / 3) with hf | hf
    · rw [blendAt_low (Int.floor_le x) (by linarith)] at h0
      refine hne q ?_
      rw [← show Int.fract x = lam / M.slant from (eq_div_iff hs0.ne').2 (by linarith)]
      linarith
    · have := mul_lt_mul_of_pos_left hf hs0
      linarith
  · -- just before it
    have htop : (M.lineStrand r).top = 2 * M.step + 1 * (M.size : ℤ) := by
      rw [h.joins r hr, show (r : ℤ) + 1 = 0 + 1 * (M.line.length : ℤ) by omega,
        M.linePlace_add h.length_pos, h.start]
    have hlast : M.line.length - 1 = r := by omega
    have hb12 := h.before
    simp only [hlast] at hb12
    obtain ⟨b1, b2⟩ := hb12
    have B1 := M.toScale.strictMono_angle
      (show M.step + 1 * (M.size : ℤ) < (M.lineStrand r).bottom - (M.lineStrand r).width by
        linarith)
    have B2 := M.toScale.strictMono_angle
      (show (M.lineStrand r).bottom + (M.lineStrand r).width < M.step + 2 * (M.size : ℤ) by
        linarith)
    rw [M.toScale.angle_add] at B1 B2
    rw [htop, M.toScale.angle_add] at he
    push_cast at B1 B2 he
    set G := M.toScale.angle (M.lineStrand r).bottom - 2 * Real.pi - M.toScale.angle M.step
    have hG : M.slant ≤ G ∧ G ≤ 2 * Real.pi - 4 * M.slant := ⟨by linarith, by linarith⟩
    have eD : (1 - blendAt x) * (G - M.slant) + M.slant * (1 - Int.fract x) + lam =
        2 * Real.pi * ((m - q - 1 : ℤ) : ℝ) := by
      subst hb
      push_cast
      linear_combination he
    have hu := mul_nonneg (show 0 ≤ 1 - blendAt x by linarith)
      (show 0 ≤ G - M.slant by linarith [hG.1])
    have hu' := mul_le_of_le_one_left (show 0 ≤ G - M.slant by linarith [hG.1])
      (show 1 - blendAt x ≤ 1 by linarith)
    have hv := mul_nonneg hs0.le (show 0 ≤ 1 - Int.fract x by linarith)
    have hv' := mul_le_of_le_one_right hs0.le (show 1 - Int.fract x ≤ 1 by linarith)
    have h0 : (1 - blendAt x) * (G - M.slant) + M.slant * (1 - Int.fract x) + lam = 0 := by
      have hz : m - q - 1 = 0 := eq_zero_of_abs_two_pi_mul_lt (by
        rw [← eD, abs_lt]; constructor <;> linarith [hG.2, Real.pi_gt_three])
      simpa [hz] using eD
    rcases le_or_gt (2 / 3) (Int.fract x) with hf | hf
    · rw [blendAt_high (i := ⌊x⌋) (by linarith) (Int.lt_floor_add_one x)] at h0
      refine hne (q + 1) ?_
      have hr1 : ((r : ℕ) : ℝ) + 1 = M.line.length := by exact_mod_cast hr0
      rw [← show Int.fract x - 1 = lam / M.slant from (eq_div_iff hs0.ne').2 (by linarith)]
      push_cast
      linarith
    · have := mul_lt_mul_of_pos_left (show (1 : ℝ) / 3 < 1 - Int.fract x by linarith) hs0
      linarith

/-- **Where a small translate of the line meets the braid**: next to the crossing only. -/
theorem IsLine.mem_braid_iff (h : M.IsLine) {x lam : ℝ} (hlam : |lam| ≤ M.slant / 4) :
    surfacePoint (M.lineAngle x + lam) x ∈ M.braid.carrier ↔
      ∃ k : ℤ, x = 2 + lam / M.slant + k * M.line.length := by
  obtain ⟨hs0, -, -⟩ := h.slant_spec
  constructor
  · intro hx
    by_contra hne
    exact M.toScale.notMem_braidKnot M.turns_pos M.period_pos M.slope_eq M.end_eq
      (List.Subset.refl _) (h.onLine_lineAngle x (hlam.trans (by linarith))).1
      (h.avoids_braid hlam (not_exists.1 hne)) hx
  · rintro ⟨k, rfl⟩
    set T := 2 + lam / M.slant with hT
    have hT' : |T - 2| ≤ 1 / 4 := by
      rw [hT, add_sub_cancel_left, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
      linarith
    obtain ⟨T0, T1⟩ := abs_le.1 hT'
    have hw : (3 : ℝ) ≤ M.turns := by exact_mod_cast h.turns_gt
    refine mem_iUnion.2 ⟨0, 2 * Real.pi * T / M.turns, ?_⟩
    refine (braidKnot_eq M.turns_pos M.period_pos (by linarith) (by linarith)).trans ?_
    rw [h.lineAngle_add, h.lineAngle_crossing (hT'.trans (by norm_num)),
      show ∀ c : ℝ, c - M.slant * (T - 2) + 2 * Real.pi * k + lam = c + 2 * Real.pi * k from
        fun c => by rw [hT]; field_simp; ring,
      show (k : ℝ) * M.line.length = ((k * M.line.length : ℤ) : ℝ) by push_cast; ring,
      surfacePoint_add_periods]

end Model

/-- The strands of type IX form a line. -/
theorem modelIX_isLine : modelIX.IsLine :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- The strands of type X form a line. -/
theorem modelX_isLine : modelX.IsLine :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

end FloerLinks.Greene.Sporadic

end
