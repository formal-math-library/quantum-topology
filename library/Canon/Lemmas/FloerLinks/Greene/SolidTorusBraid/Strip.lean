/-
Curves between the strands of a one bridge braid on the surface of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Knot

/-!
# Strips between the strands

A line parallel to the segment through a place `u` near `0` follows a strip between two strands
for `L` turns, and ends at a place mirrored by a second `v`.  Beyond quarter turns at its ends it is
bent to given angles `c₀` and `-c₁`; the resulting curve misses the knot and reads its passes as
the segment does.

## Main results

* `surfacePoint_notMem`: when a point of the surface misses the knot.
* `IsStrip.mem`: the curve lies on both sides and misses the knot.
* `IsStrip.pass`: it passes on the same side as the segment.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped Topology

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

/-! ### The sides of an angle -/

/-- Below the hole the image on the second side is inside the second puncture. -/
theorem outerRadius_lt_one_of_lt {b : ℝ} (h : meridRadius b ≤ lowEnd) (x : ℝ) :
    outerRadius b x < 1 := by
  have hax : axial b < 0 := by
    refine div_neg_of_neg_of_pos ?_ (denom_meridRadius_pos b)
    have := lowEnd_bounds.2
    nlinarith [meridRadius_pos b, holeCentre_bounds.1]
  exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by linarith [side_spec.2.1]) hax) (surfaceNorm_pos b x))

/-- Above the hole the image on the second side is outside the second puncture. -/
theorem one_lt_outerRadius_of_le {b : ℝ} (h : highEnd ≤ meridRadius b) (x : ℝ) :
    1 < outerRadius b x := by
  have hax : 0 < axial b := by
    refine div_pos ?_ (denom_meridRadius_pos b)
    have := pow_lt_pow_left₀ (show holeCentre < meridRadius b by
      linarith [holeCentre_bounds.2, highEnd_bounds.1])
        (by linarith [holeCentre_bounds.1]) two_ne_zero
    linarith
  exact lt_add_of_pos_right _ (div_pos (mul_pos (by linarith [side_spec.2.1]) hax)
    (surfaceNorm_pos b x))

/-- Within a turn the angle is near the rim before the far foot and near the centred hole after
it. -/
theorem cos_turnAngle {δ p : ℝ} (hδ : 0 < δ) (hp : Int.fract p ≠ 0) :
    (Int.fract p < δ → Real.cos (1 / 4) ≤ Real.cos (turnAngle δ p)) ∧
      (δ < Int.fract p → Real.cos (turnAngle δ p) ≤ -Real.cos (1 / 4)) := by
  have h0 : 0 < Int.fract p := (Int.fract_nonneg p).lt_of_ne (Ne.symm hp)
  have e : Real.cos (turnAngle δ p) = Real.cos (bandAngle δ (Int.fract p)) := by
    rw [turnAngle, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
  have key : ∀ {e : ℝ}, |e| ≤ 1 / 4 → Real.cos (1 / 4) ≤ Real.cos e := fun {e} he => by
    rw [← Real.cos_abs e]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg e) (by linarith [Real.pi_gt_three]) he
  rw [e]
  constructor
  · intro h
    rw [(bandAngle_lower h0 h).1]
    exact key (bandAngle_lower h0 h).2
  · intro h
    obtain ⟨e', he⟩ := bandAngle_upper hδ h (Int.fract_lt_one p)
    rw [e', add_comm, Real.cos_add_pi]
    exact neg_le_neg (key he)

/-- A numerical bound on the cosine of a quarter. -/
theorem cos_quarter : 7 / 8 ≤ Real.cos (1 / 4) := by
  have := Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ))
  linarith

/-- The radius over a place that is not a foot is off the interval of the right hole. -/
theorem meridRadius_turnAngle {δ p : ℝ} (hδ : 0 < δ) (hp : Int.fract p ≠ 0) :
    (Int.fract p < δ → highEnd < meridRadius (turnAngle δ p)) ∧
      (δ < Int.fract p → meridRadius (turnAngle δ p) < lowEnd) :=
  ⟨fun h => (one_lt_outerRadius (cos_quarter.trans ((cos_turnAngle hδ hp).1 h)) 0).1,
    fun h => (outerRadius_lt_one
      (((cos_turnAngle hδ hp).2 h).trans (by linarith [cos_quarter])) 0).1⟩

/-- The map of one turn is odd about the middle of the feet. -/
theorem turnAngle_reflect {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (p : ℝ) :
    turnAngle δ (δ - p) = -turnAngle δ p := by
  obtain ⟨f, hf, m, rfl⟩ : ∃ f ∈ Ico (0 : ℝ) 1, ∃ m : ℤ, p = f + m :=
    ⟨Int.fract p, ⟨Int.fract_nonneg p, Int.fract_lt_one p⟩, ⌊p⌋, (Int.fract_add_floor p).symm⟩
  rw [show δ - (f + m) = δ - f + ((-m : ℤ) : ℝ) by push_cast; ring, turnAngle_add_int,
    turnAngle_add_int]
  suffices turnAngle δ (δ - f) = -turnAngle δ f by rw [this]; push_cast; ring
  have hf0 : turnAngle δ f = bandAngle δ f := by
    rw [turnAngle, Int.fract_eq_self.2 hf, Int.floor_eq_zero_iff.2 hf]; simp
  rw [hf0]
  rcases hf.1.eq_or_lt with h | h
  · rw [← h, sub_zero, bandAngle_zero, turnAngle, Int.fract_eq_self.2 ⟨hδ.le, hδ1⟩,
      bandAngle_self hδ.ne', Int.floor_eq_zero_iff.2 ⟨hδ.le, hδ1⟩]
    simp
  rcases lt_trichotomy f δ with h' | h' | h'
  · have hI : δ - f ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [turnAngle, Int.fract_eq_self.2 hI, Int.floor_eq_zero_iff.2 hI,
      (bandAngle_lower (show 0 < δ - f by linarith) (by linarith)).1, (bandAngle_lower h h').1]
    field_simp
    push_cast
    ring
  · rw [h', sub_self, turnAngle, Int.fract_zero, bandAngle_zero, bandAngle_self hδ.ne']
    simp
  · have hI : δ - f + 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith⟩
    have e : δ - f = δ - f + 1 + ((-1 : ℤ) : ℝ) := by push_cast; ring
    rw [e, turnAngle_add_int, turnAngle, Int.fract_eq_self.2 hI, Int.floor_eq_zero_iff.2 hI,
      (bandAngle_upper hδ (show δ < δ - f + 1 by linarith [hf.2]) (by linarith)).1,
      (bandAngle_upper hδ h' hf.2).1]
    have : (1 : ℝ) - δ ≠ 0 := by linarith
    field_simp
    push_cast
    ring

/-! ### Missing the knot -/

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- A point of both sides is on the surface. -/
theorem mem_frontier_of_mem_sides {y : S3} (h1 : y ∈ sideOne) (h2 : y ∈ sideTwo) :
    y ∈ frontier sideOne :=
  isSmoothHeegaardSplitting_sides.inter_eq_frontier_fst ▸ ⟨h1, h2⟩

/-- **A point of the surface misses the knot** when at every strand over it the cosine differs,
or the sine does off the hole. -/
theorem surfacePoint_notMem (hw : 0 < w) (hn : 0 < n) {b x : ℝ}
    (h : ∀ d : ℤ, 0 ≤ x + d → x + d < w → Real.cos b ≠ Real.cos (braidAngle w a n (x + d)) ∨
      0 < holeFn b x ∧ Real.sin b ≠ Real.sin (braidAngle w a n (x + d))) :
    surfacePoint b x ∉ (braidKnot hw hn a).carrier := by
  simp only [Knot.Link.carrier, mem_iUnion, mem_range, not_exists]
  intro i t ht
  rw [Subsingleton.elim i 0, braidKnot_apply] at ht
  obtain ⟨hh, hc, e, he⟩ := surfacePoint_eq_iff.1 ht.symm
  obtain ⟨p0, p1⟩ := braidPlace_mem hw (w * t / (2 * Real.pi))
  set P := braidPlace w (w * t / (2 * Real.pi))
  have hP : x + ((-e : ℤ) : ℝ) = P := by rw [he]; push_cast; ring
  rcases h (-e) (hP ▸ p0) (hP ▸ p1) with hne | ⟨hpos, hne⟩
  · exact hne (hP.symm ▸ hc)
  · rw [← hP, surfaceHeight_add_intCast, surfaceHeight, surfaceHeight] at hh
    rw [← hP] at hc
    rw [heightFactor_congr hc, holeFn_congr hc] at hh
    rw [holeFn_congr hc] at hpos
    have hne' := mul_ne_zero
      (Real.sqrt_pos.2 (heightFactor_pos (braidAngle w a n (x + ((-e : ℤ) : ℝ))) x)).ne'
      (Real.sqrt_pos.2 hpos).ne'
    rw [mul_assoc, mul_assoc] at hh
    exact hne (mul_right_cancel₀ hne' hh)

/-- Off the hole it is enough that the angle is no angle of a strand. -/
theorem surfacePoint_notMem_of_pos (hw : 0 < w) (hn : 0 < n) {b x : ℝ} (hpos : 0 < holeFn b x)
    (h : ∀ d m : ℤ, 0 ≤ x + d → x + d < w → b ≠ braidAngle w a n (x + d) + 2 * Real.pi * m) :
    surfacePoint b x ∉ (braidKnot hw hn a).carrier := by
  refine surfacePoint_notMem hw hn fun d h0 h1 => ?_
  by_cases hc : Real.cos b = Real.cos (braidAngle w a n (x + d))
  · refine Or.inr ⟨hpos, fun hs => ?_⟩
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact h d m h0 h1 (by linarith)
  · exact Or.inl hc

/-! ### The strips -/

/-- The bend between two quarter turns. -/
def bend (y : ℝ) : ℝ := max 0 (min 1 (12 * y))

/-- The bend takes values in the unit interval. -/
theorem bend_mem (y : ℝ) : 0 ≤ bend y ∧ bend y ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The bend is zero up to zero. -/
theorem bend_of_nonpos {y : ℝ} (h : y ≤ 0) : bend y = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The bend is one from a twelfth on. -/
theorem bend_of_le {y : ℝ} (h : 1 / 12 ≤ y) : bend y = 1 := by
  rw [bend, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The angle of the curve along the strip through `u` that ends at the mirror of `v`: from `c₀`
to an angle congruent to `-c₁`. -/
def stripAngle (w : ℕ) (a : ℤ) (n : ℕ) (u v : ℝ) (L : ℕ) (c₀ c₁ T : ℝ) : ℝ :=
  parallelAngle w a n u T + (1 - bend (T - 1 / 4)) * (c₀ - turnAngle (endPlace w a n) u) +
    bend (T - (L - 1 / 3)) * (turnAngle (endPlace w a n) v - c₁)

/-- The angle along a strip is continuous. -/
theorem continuous_stripAngle (u v : ℝ) (L : ℕ) (c₀ c₁ : ℝ) :
    Continuous (stripAngle w a n u v L c₀ c₁) := by
  have := (contDiff_parallelAngle (w := w) (a := a) (n := n) u).continuous
  unfold stripAngle bend
  fun_prop

/-- The place `u` is next to the place `0` over `L` turns, and the angle `c` is reached from it
without meeting a strand. -/
structure IsGap (w : ℕ) (a : ℤ) (n : ℕ) (L : ℕ) (u c : ℝ) : Prop where
  ne_zero : u ≠ 0
  free : ∀ d m : ℤ, -(L : ℤ) < d → d ≤ w → d * braidSlope w a n + m ∈ uIcc 0 u →
    d * braidSlope w a n + m = 0
  near : turnAngle (endPlace w a n) u ≤ c ∧ c < -seamAngle ∨
    -seamAngle < c ∧ c ≤ turnAngle (endPlace w a n) u
  radius : meridRadius c < lowEnd ∨ highEnd < meridRadius c

/-- The data of a strip of `L` turns: a gap at the start, and one at the end after turning the
surface over. -/
structure IsStrip (w : ℕ) (a : ℤ) (n : ℕ) (u v : ℝ) (L : ℕ) (c₀ c₁ : ℝ) : Prop where
  pos_width : 0 < w
  pos_period : 0 < n
  pos : 0 < L
  le : L ≤ w
  first : IsGap w a n L u c₀
  last : IsGap w a n L v c₁
  meet : ∃ M : ℤ, u + v + L * braidSlope w a n = w * braidSlope w a n + M

variable {u v c₀ c₁ : ℝ} {L : ℕ}

/-- The way from a gap to its parallel meets no strand. -/
theorem IsGap.not_strand {c : ℝ} (hw : 0 < w) (hn : 0 < n) (h : IsGap w a n L u c) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {d : ℤ} (hd : -(L : ℤ) < d) (hdw : d ≤ w) (m : ℤ) :
    c + θ * (turnAngle (endPlace w a n) u - c) ≠
      turnAngle (endPlace w a n) (d * braidSlope w a n + m) := by
  intro he
  have hmono := strictMono_turnAngle (endPlace_mem (a := a) hw hn).1
  have hT0 : turnAngle (endPlace w a n) 0 = -seamAngle := by simp [turnAngle, bandAngle_zero]
  rcases h.near with ⟨s0, s1⟩ | ⟨s0, s1⟩
  · have hu : u ≤ d * braidSlope w a n + m := hmono.le_iff_le.1 (by nlinarith)
    have hlt : d * braidSlope w a n + m < 0 := hmono.lt_iff_lt.1 (by rw [hT0]; nlinarith)
    exact hlt.ne (h.free d m hd hdw (mem_uIcc.2 (Or.inr ⟨hu, hlt.le⟩)))
  · have hu : d * braidSlope w a n + m ≤ u := hmono.le_iff_le.1 (by nlinarith)
    have hgt : 0 < d * braidSlope w a n + m := hmono.lt_iff_lt.1 (by rw [hT0]; nlinarith)
    exact hgt.ne' (h.free d m hd hdw (mem_uIcc.2 (Or.inl ⟨hgt.le, hu⟩)))

namespace IsStrip

/-- The place of a strip is not that of a strand. -/
theorem mul_add_ne (h : IsStrip w a n u v L c₀ c₁) {d : ℤ} (hd : -(L : ℤ) < d) (hdw : d ≤ w)
    (m : ℤ) : d * braidSlope w a n + m ≠ u := fun he =>
  h.first.ne_zero (he ▸ h.first.free d m hd hdw (he ▸ right_mem_uIcc))

/-- At a crossing inside the strip the line is at no foot, on the side of the segment. -/
theorem crossing_side (h : IsStrip w a n u v L c₀ c₁) {k : ℕ} (h0 : 0 < k) (hk : k < L) :
    let p := u + (k : ℝ) * braidSlope w a n
    Int.fract p ≠ 0 ∧ Int.fract p ≠ endPlace w a n ∧
      (Int.fract p < endPlace w a n ↔ Int.fract (k * braidSlope w a n) < endPlace w a n) := by
  intro p
  set c := braidSlope w a n
  set δ := endPlace w a n
  obtain ⟨hδ0, hδ1⟩ := endPlace_mem (a := a) h.pos_width h.pos_period
  have hwle := h.le
  have hmid : ∀ t ∈ uIcc ((k : ℝ) * c) p, ∀ m : ℤ, t = m ∨ t = δ + m → False := by
    intro t ht m htm
    have ht' : t - k * c ∈ uIcc 0 u := by
      rw [mem_uIcc] at ht ⊢
      rcases ht with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    rcases htm with rfl | rfl
    · have := h.first.free (-(k : ℤ)) m (by omega) (by omega) (by
          push_cast; convert ht' using 1; ring)
      refine mul_braidSlope_ne_int h.pos_period (a := a) (i := (k : ℤ)) (w := w) (by omega)
        (by omega) m ?_
      push_cast at this ⊢
      linarith
    · have e : δ + (m : ℝ) - k * c =
          (((w : ℤ) - k : ℤ) : ℝ) * c + ((m - ⌊(w : ℝ) * c⌋ : ℤ) : ℝ) := by
        simp only [δ, endPlace, Int.fract]
        push_cast
        ring
      have := h.first.free ((w : ℤ) - k) (m - ⌊(w : ℝ) * c⌋) (by omega) (by omega) (e ▸ ht')
      refine mul_braidSlope_ne_int h.pos_period (a := a) (i := (w : ℤ) - k) (w := w) (by omega)
        (by omega) (⌊(w : ℝ) * c⌋ - m) ?_
      push_cast at this ⊢
      linarith
  have hf : ⌊p⌋ = ⌊(k : ℝ) * c⌋ := by
    rcases lt_trichotomy ⌊p⌋ ⌊(k : ℝ) * c⌋ with hl | hl | hl
    · refine (hmid _ (mem_uIcc.2 (Or.inr ⟨?_, Int.floor_le _⟩)) _ (Or.inl rfl)).elim
      exact (Int.lt_floor_add_one p).le.trans (by exact_mod_cast hl)
    · exact hl
    · refine (hmid _ (mem_uIcc.2 (Or.inl ⟨?_, Int.floor_le p⟩)) _ (Or.inl rfl)).elim
      exact (Int.lt_floor_add_one _).le.trans (by exact_mod_cast hl)
  have e1 := Int.fract_add_floor p
  have e2 := Int.fract_add_floor ((k : ℝ) * c)
  refine ⟨fun he => hmid p right_mem_uIcc ⌊p⌋ (Or.inl (by linarith)),
    fun he => hmid p right_mem_uIcc ⌊p⌋ (Or.inr (by linarith)), ?_⟩
  rw [hf] at e1
  constructor <;> intro hlt
  · by_contra hge
    exact hmid (δ + (⌊(k : ℝ) * c⌋ : ℤ))
      (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith [not_lt.1 hge]⟩)) _ (Or.inr rfl)
  · by_contra hge
    exact hmid (δ + (⌊(k : ℝ) * c⌋ : ℤ))
      (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith [not_lt.1 hge]⟩)) _ (Or.inr rfl)

/-- The first stretch of a strip. -/
theorem stripAngle_first (h : IsStrip w a n u v L c₀ c₁) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ 1 / 3) :
    stripAngle w a n u v L c₀ c₁ T =
      c₀ + bend (T - 1 / 4) * (turnAngle (endPlace w a n) u - c₀) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast h.pos
  rw [stripAngle, bend_of_nonpos (show T - ((L : ℝ) - 1 / 3) ≤ 0 by linarith),
    parallelAngle_flat (i := 0) (by rw [abs_le]; push_cast; constructor <;> linarith)]
  simp
  ring

/-- The last stretch of a strip. -/
theorem stripAngle_last (h : IsStrip w a n u v L c₀ c₁) {T : ℝ} (h0 : (L : ℝ) - 1 / 3 ≤ T)
    (h1 : T ≤ L) : ∃ N : ℤ, stripAngle w a n u v L c₀ c₁ T =
      -(c₁ + (1 - bend (T - (L - 1 / 3))) * (turnAngle (endPlace w a n) v - c₁)) +
        2 * Real.pi * N := by
  obtain ⟨M, hM⟩ := h.meet
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast h.pos
  obtain ⟨hδ0, hδ1⟩ := endPlace_mem (a := a) h.pos_width h.pos_period
  refine ⟨⌊(w : ℝ) * braidSlope w a n⌋ + M, ?_⟩
  rw [stripAngle, bend_of_le (show 1 / 12 ≤ T - 1 / 4 by linarith),
    parallelAngle_flat (i := (L : ℤ)) (by rw [abs_le]; push_cast; constructor <;> linarith),
    show u + ((L : ℤ) : ℝ) * braidSlope w a n =
      endPlace w a n - v + ((⌊(w : ℝ) * braidSlope w a n⌋ + M : ℤ) : ℝ) by
      simp only [endPlace, Int.fract]; push_cast; linarith,
    turnAngle_add_int, turnAngle_reflect hδ0 hδ1]
  ring

/-- In the middle a strip follows its parallel. -/
theorem stripAngle_middle (h : IsStrip w a n u v L c₀ c₁) {T : ℝ} (h0 : 1 / 3 ≤ T)
    (h1 : T ≤ (L : ℝ) - 1 / 3) : stripAngle w a n u v L c₀ c₁ T = parallelAngle w a n u T := by
  have := h.pos
  rw [stripAngle, bend_of_le (by linarith), bend_of_nonpos (by linarith)]
  ring

/-- The curve stays off the right hole. -/
theorem holeFn_pos (h : IsStrip w a n u v L c₀ c₁) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ L) :
    0 < holeFn (stripAngle w a n u v L c₀ c₁ T) T := by
  obtain ⟨r1, r2⟩ := abs_le.1 (abs_sub_round T)
  set i := round T
  rcases le_or_gt (1 / 4) |T - (i : ℝ)| with hfar | hnear
  · refine holeFn_pos_of_cos_nonpos ?_
    rw [show 2 * Real.pi * T = 2 * Real.pi * (T - i) + i * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    have hpi := Real.pi_pos
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · have := mul_le_mul_of_nonneg_left hfar Real.two_pi_pos.le
      linarith
    · have := mul_le_mul_of_nonneg_left (abs_le.2 ⟨r1, r2⟩) Real.two_pi_pos.le
      linarith
  obtain ⟨a1, a2⟩ := abs_lt.1 hnear
  have hi0 : 0 ≤ i := by
    have : (((-1 : ℤ) : ℝ)) < i := by push_cast; linarith
    have : (-1 : ℤ) < i := by exact_mod_cast this
    omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hi0
  rw [hk] at a1 a2
  push_cast at a1 a2
  refine holeFn_pos_of_radius ?_ T
  have hkL : k ≤ L := by
    have : (k : ℝ) < ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0, Nat.cast_zero] at a1 a2
    rw [h.stripAngle_first h0 (by linarith), bend_of_nonpos (by linarith), zero_mul, add_zero]
    exact h.first.radius
  rcases hkL.lt_or_eq with hkL | hkL
  · have e1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have e2 : (k : ℝ) + 1 ≤ L := by exact_mod_cast hkL
    rw [h.stripAngle_middle (by linarith) (by linarith),
      parallelAngle_flat (i := (k : ℤ)) (by rw [abs_le]; push_cast; constructor <;> linarith)]
    obtain ⟨p0, pδ, -⟩ := h.crossing_side hk0 hkL
    obtain ⟨hup, hdown⟩ := meridRadius_turnAngle
      (endPlace_mem (a := a) h.pos_width h.pos_period).1 p0
    rcases lt_or_gt_of_ne pδ with hlt | hlt
    · exact Or.inr (by simpa using hup hlt)
    · exact Or.inl (by simpa using hdown hlt)
  · rw [hkL] at a1 a2
    obtain ⟨N, hN⟩ := h.stripAngle_last (show (L : ℝ) - 1 / 3 ≤ T by linarith) h1
    rw [bend_of_le (show 1 / 12 ≤ T - ((L : ℝ) - 1 / 3) by linarith), sub_self, zero_mul,
      add_zero] at hN
    rw [hN, meridRadius_congr (a' := c₁) (by
      rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi, Real.cos_neg])]
    exact h.last.radius

/-- **The curve lies on both sides and misses the knot.** -/
theorem mem (h : IsStrip w a n u v L c₀ c₁) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ L) :
    surfacePoint (stripAngle w a n u v L c₀ c₁ T) T ∈ frontier sideOne \
      (braidKnot h.pos_width h.pos_period a).carrier := by
  have hpos := h.holeFn_pos h0 h1
  refine ⟨mem_frontier_of_mem_sides (surfacePoint_mem_sideOne hpos.le)
    (surfacePoint_mem_sideTwo (Or.inl hpos)), surfacePoint_notMem_of_pos _ _ hpos
    fun d m hd0 hd1 he => ?_⟩
  have hwle := h.le
  set c := braidSlope w a n
  obtain ⟨hδ0, hδ1⟩ := endPlace_mem (a := a) h.pos_width h.pos_period
  rcases le_or_gt T (1 / 3) with hT | hT
  · have hd : (-1 : ℤ) < d := by
      have : ((-1 : ℤ) : ℝ) < d := by push_cast; linarith
      exact_mod_cast this
    have hdw : d < (w : ℤ) := by
      have : (d : ℝ) < ((w : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [h.stripAngle_first h0 hT,
      braidAngle_flat (i := d) (by rw [abs_le]; constructor <;> linarith), crossingAngle,
      ← turnAngle_add_int] at he
    have := h.pos
    exact h.first.not_strand h.pos_width h.pos_period (bend_mem _).1 (bend_mem _).2 (d := d)
      (by omega) hdw.le m he
  rcases le_or_gt T ((L : ℝ) - 1 / 3) with hT' | hT'
  · have hd : -(L : ℤ) < d := by
      have : ((-(L : ℤ) : ℤ) : ℝ) < d := by push_cast; linarith
      exact_mod_cast this
    have hdw : d ≤ (w : ℤ) := by
      have : (d : ℝ) < ((w : ℤ) : ℝ) := by push_cast; linarith
      exact (Int.cast_lt.1 this).le
    rw [h.stripAngle_middle hT.le hT', braidAngle, parallelAngle_shift, zero_add,
      parallelAngle_eq_iff h.pos_width h.pos_period] at he
    exact h.mul_add_ne hd hdw m he.symm
  · set j := (L : ℤ) + d with hj
    have hjb : 0 ≤ j ∧ j ≤ w := by
      have e1 : ((-1 : ℤ) : ℝ) < j := by rw [hj]; push_cast; linarith
      have e2 : (j : ℝ) < (((w : ℤ) + 1 : ℤ) : ℝ) := by rw [hj]; push_cast; linarith
      have e1' : (-1 : ℤ) < j := by exact_mod_cast e1
      have e2' : j < (w : ℤ) + 1 := by exact_mod_cast e2
      omega
    obtain ⟨N, hN⟩ := h.stripAngle_last hT'.le h1
    rw [hN, braidAngle_flat (i := j)
      (by rw [hj, abs_le]; push_cast; constructor <;> linarith), crossingAngle,
      ← turnAngle_add_int] at he
    have := h.pos
    refine h.last.not_strand h.pos_width h.pos_period (θ := 1 - bend (T - (L - 1 / 3)))
      (by linarith [(bend_mem (T - (L - 1 / 3))).2]) (by linarith [(bend_mem (T - (L - 1 / 3))).1])
      (d := (w : ℤ) - j) (by omega) (by omega) (-⌊(w : ℝ) * c⌋ - m + N) ?_
    rw [show (((w : ℤ) - j : ℤ) : ℝ) * c + ((-⌊(w : ℝ) * c⌋ - m + N : ℤ) : ℝ) =
        endPlace w a n - (j * c + m) + N by
      simp only [endPlace, Int.fract, c]; push_cast; ring, turnAngle_add_int,
      turnAngle_reflect hδ0 hδ1]
    linarith

/-- **The curve passes on the side of the segment** at each crossing inside. -/
theorem pass (h : IsStrip w a n u v L c₀ c₁) {k : ℕ} (h0 : 0 < k) (hk : k < L) :
    (residue a n k < residue a n w → highEnd < meridRadius (stripAngle w a n u v L c₀ c₁ k)) ∧
      (¬ residue a n k < residue a n w →
        meridRadius (stripAngle w a n u v L c₀ c₁ k) < lowEnd) := by
  have hwle := h.le
  have e1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have e2 : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
  rw [h.stripAngle_middle (by linarith) (by linarith),
    parallelAngle_flat (i := (k : ℤ)) (by simp), Int.cast_natCast]
  obtain ⟨p0, pδ, hiff⟩ := h.crossing_side h0 hk
  obtain ⟨hδ0, hδ1⟩ := endPlace_mem (a := a) h.pos_width h.pos_period
  obtain ⟨s1, s2⟩ := crossingAngle_spec (w := w) (a := a) h.pos_period h0 (by omega)
  obtain ⟨-, hk0⟩ := fract_mul_braidSlope (w := w) (a := a) h.pos_period h0 (by omega)
  have hcr := cos_turnAngle hδ0 hk0.ne'
  have hq := cos_quarter
  rw [crossingAngle, Int.cast_natCast] at s1 s2
  constructor <;> intro hres
  · refine (meridRadius_turnAngle hδ0 p0).1 (hiff.2 ?_)
    by_contra hge
    rcases (not_lt.1 hge).eq_or_lt with heq | hgt
    · have hr := s1 hres
      rw [turnAngle, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi, ← heq,
        bandAngle_self hδ0.ne', cos_seamAngle] at hr
      linarith [seamCos_bounds.2]
    · linarith [s1 hres, hcr.2 hgt]
  · refine (meridRadius_turnAngle hδ0 p0).2
      (lt_of_le_of_ne (not_lt.1 fun hlt => ?_) pδ.symm)
    linarith [s2 hres, hcr.1 (hiff.1 hlt)]

end IsStrip

end FloerLinks.Greene.SolidTorusBraid

end
