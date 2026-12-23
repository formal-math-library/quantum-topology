/-
The framed link of a relative 2-handlebody near its standing 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.DrawnCores
import Canon.Lemmas.FurtherNotions.KirbyFullness.FootFrames
import Canon.Lemmas.FurtherNotions.KirbyFullness.Rise
import Canon.Lemmas.FurtherNotions.KirbyFullness.StandardFans

/-!
# Fans at standing 1-handles

The framed link of a relative 2-handlebody with standing 1-handles, which runs straight through the
tubes of all 1-handles, is drawn in space as a set that is steep near all feet.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Handlebody.HasFans`: families of bands that run straight through
  the tubes of all 1-handles.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.HasFans.isRadial`: the drawing of the cores.
-/

open Set Function Filter Topology Metric Skein Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The point of a foot with the coordinates `v` lies at the distance `‖v‖ / 8` from the middle of
the foot. -/
theorem distSq_standardFoot (i : ℕ) (z : ℝ) (e : Bool) (v : Space) :
    distSq (2 * i + e.toNat) z (standardFoot i z e v) = ‖v‖ ^ 2 / 64 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, distSq]
  cases e
  · simp [standardFoot]
    ring
  · simp [standardFoot]
    ring

/-- Both feet of the handle `i` stand on the floor for `i < s` and at the height `1 / 2`
otherwise. -/
theorem footHeight_two_mul_add (s i : ℕ) (e : Bool) :
    footHeight (2 * s) (2 * i + e.toNat) = if i < s then 0 else 1 / 2 := by
  have h : 2 * i + e.toNat < 2 * s ↔ i < s := by
    have := e.toNat_le
    omega
  simp only [footHeight, h]

/-- Every number is the number of a foot. -/
theorem exists_eq_two_mul_add (j : ℕ) : ∃ (i : ℕ) (e : Bool), j = 2 * i + e.toNat := by
  refine ⟨j / 2, decide (j % 2 = 1), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega

section Standing

variable {s t m n : ℕ} {W : Handlebody s t}
  (hW : W.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)})

include hW in
/-- The feet that do not hang from the ceiling. -/
theorem standardFoot_mem_feet {i : ℕ} (hi : i < s + m) :
    standardFoot i (if i < s then 0 else 1 / 2) ∈ W.region.feet := by
  split_ifs with h
  · exact Or.inl (Or.inl ⟨i, h, rfl⟩)
  · refine Or.inl (Or.inr ?_)
    rw [hW]
    exact ⟨i - s, by omega, by rw [Nat.add_sub_cancel' (not_lt.1 h)]⟩

/-- The attaching map of a standard handle determines the number and the height of the handle. -/
theorem standardFoot_inj {i j : ℕ} {z z' : ℝ} (h : standardFoot i z = standardFoot j z') :
    i = j ∧ z = z' := by
  have h1 := congrArg (fun φ : AttachingMap => φ false 0 2) h
  simp only [standardFoot_apply_two, PiLp.zero_apply, zero_div, add_zero] at h1
  have h2 := congrArg (fun φ : AttachingMap => φ false 0 0) h
  simp only [standardFoot_apply_zero] at h2
  exact ⟨by simpa using h2, h1⟩

include hW in
/-- The feet of `W` belong to `s` handles on the floor, `m` further handles at the height `1 / 2`
and `t` handles on the ceiling. -/
theorem standardFoot_mem_feet_iff {i : ℕ} {z : ℝ} : standardFoot i z ∈ W.region.feet ↔
    i < s + m ∧ z = (if i < s then 0 else 1 / 2) ∨ i < t ∧ z = W.height := by
  constructor
  · rintro ((⟨j, hj, h⟩ | h) | ⟨j, hj, h⟩)
    · obtain ⟨rfl, rfl⟩ := standardFoot_inj h
      exact Or.inl ⟨by omega, (if_pos hj).symm⟩
    · rw [hW] at h
      obtain ⟨j, hj, h⟩ := h
      obtain ⟨rfl, rfl⟩ := standardFoot_inj h
      exact Or.inl ⟨by omega, (if_neg (by omega)).symm⟩
    · obtain ⟨rfl, rfl⟩ := standardFoot_inj h
      exact Or.inr ⟨hj, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact standardFoot_mem_feet hW h
    · exact Or.inr ⟨i, h, rfl⟩

/-- The number of a foot determines the handle and the side of the foot. -/
theorem two_mul_add_toNat_inj {i i' : ℕ} {e e' : Bool} (h : 2 * i + e.toNat = 2 * i' + e'.toNat) :
    i = i' ∧ e = e' := by
  cases e <;> cases e' <;> simp at h ⊢ <;> omega

include hW in
/-- The drawing outside the open balls of the feet, when the 1-handles stand in a row. -/
theorem mem_drawn_iff {A : Set W.region.Front} {p : Space} :
    p ∈ W.region.drawn A ↔ p ∈ W.region.trace A ∧ ∀ (i : ℕ) (z : ℝ) (e : Bool),
      standardFoot i z ∈ W.region.feet → 1 / 16 ≤ distSq (2 * i + e.toNat) z p := by
  refine and_congr_right fun _ => ⟨fun h i z e hi => not_lt.1 fun hlt => h _ hi e
    ⟨footCoord i z e p, mem_ball_zero_iff.2 ?_, standardFoot_footCoord i z e p⟩, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [norm_footCoord_sq]
    linarith
  · rintro h φ hφ e ⟨v, hv, rfl⟩
    obtain ⟨i, z, rfl, -⟩ := KirbyFullness.exists_eq_standardFoot hW hφ
    have h1 := h i z e hφ
    rw [distSq_standardFoot] at h1
    have h2 := pow_lt_pow_left₀ (mem_ball_zero_iff.1 hv) (norm_nonneg v) two_ne_zero
    linarith

include hW in
/-- A point near the ball of a foot, and not inside it, lies outside the open balls of all feet. -/
theorem le_distSq_of_distSq_lt (hh : 2 ≤ W.height) {p : Space} {i : ℕ} {z : ℝ} {e : Bool}
    (hi : standardFoot i z ∈ W.region.feet) (hpi : distSq (2 * i + e.toNat) z p < 17 / 100)
    (hpi' : 1 / 16 ≤ distSq (2 * i + e.toNat) z p) {i' : ℕ} {z' : ℝ} {e' : Bool}
    (hi' : standardFoot i' z' ∈ W.region.feet) : 1 / 16 ≤ distSq (2 * i' + e'.toNat) z' p := by
  refine not_lt.1 fun hlt => ?_
  obtain ⟨rfl, rfl⟩ := two_mul_add_toNat_inj (eq_of_abs_sub_middle_lt
    (abs_sub_lt_of_distSq_le hpi.le (by norm_num)) (abs_sub_lt_of_distSq_le hlt.le (by norm_num)))
  have h1 : |p 2 - z| < 1 / 2 := abs_lt_of_sq_lt_sq (by
    rw [distSq] at hpi
    nlinarith [sq_nonneg (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), sq_nonneg (p 1)]) (by norm_num)
  have h2 : |p 2 - z'| < 1 / 2 := abs_lt_of_sq_lt_sq (by
    rw [distSq] at hlt
    nlinarith [sq_nonneg (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), sq_nonneg (p 1)]) (by norm_num)
  have h3 : z = z' := by
    rw [abs_lt] at h1 h2
    rw [standardFoot_mem_feet_iff hW] at hi hi'
    rcases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hi' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · split_ifs at h1 <;> linarith
    · split_ifs at h2 <;> linarith
    · rfl
  rw [h3] at hpi'
  exact hpi'.not_gt hlt

include hW in
/-- A point between floor and ceiling at the distance `1 / 4` or more from the middles of all feet
lies outside the feet. -/
theorem mem_outside_of_le_distSq {p : Space} (h0 : 0 < p 2) (h1 : p 2 < W.height)
    (h : ∀ (i : ℕ) (z : ℝ) (e : Bool), standardFoot i z ∈ W.region.feet →
      1 / 16 ≤ distSq (2 * i + e.toNat) z p) : p ∈ W.region.outside := by
  refine ⟨⟨h0, h1⟩, fun hp => ?_⟩
  obtain ⟨φ, hφ, hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨e, v, hv, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨i, z, rfl, -⟩ := KirbyFullness.exists_eq_standardFoot hW hφ
  have h2 := h i z e hφ
  rw [distSq_standardFoot] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg v) (mem_closedBall_zero_iff.1 hv) 2
  linarith

variable {b : Fin n → ℝ × ℝ → W.region.Front} {w : ℝ} {k : AttachingMap → ℕ}

variable (W b w k) in
open Classical in
/-- The bands `b` form fans at all feet, with `k φ` legs at each foot of the handle `φ`. -/
def Handlebody.HasFans : Prop :=
  ∀ φ ∈ W.region.feet, KirbyFullness.RunsStraight W.region φ b
    (if φ ∈ standardFeet t W.height then -1 else 1) (fun j : Fin (k φ) => 8 / 3 * offset (k φ) j) w
    (7 / 2)

/-- Near a foot that does not hang from the ceiling, the frames of the bands stand on the legs of a
fan above the foot, and their second vectors point to one side of the plane of the feet. -/
theorem Handlebody.HasFans.isFrame_lower (hfan : W.HasFans b w k) (hb : IsBandFamily (𝓡 3) b)
    (hw : 0 < w) {i : ℕ} {z : ℝ} (hi : standardFoot i z ∈ W.region.feet) (hz : z ≠ W.height)
    {e : Bool} {p τ ν : Space} (hp : W.region.IsFrame id b p τ ν)
    (hpi : distSq (2 * i + e.toNat) z p < 49 / 256) :
    p 1 = 0 ∧ z < p 2 ∧ (∃ l < k (standardFoot i z), p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 +
        8 / 3 * offset (k (standardFoot i z)) l * (p 2 - z)) ∧
      ∃ x : ℝ, ∃ y > (0 : ℝ), ν = x • τ - EuclideanSpace.single 1 y := by
  have h := hfan _ hi
  rw [if_neg fun ⟨j, hj, h⟩ => hz (standardFoot_inj h).2] at h
  obtain ⟨h1, h2, h3, h4⟩ := isFrame_near_standardFoot h hb hw hi hp hpi
  simp only [one_mul] at h2 h3
  exact ⟨h1, sub_pos.1 h2, h3, h4⟩

/-- Near a foot on the ceiling, the frames of the bands stand on the legs of a fan below the foot,
and their second vectors point to one side of the plane of the feet. -/
theorem Handlebody.HasFans.isFrame_upper (hfan : W.HasFans b w k) (hb : IsBandFamily (𝓡 3) b)
    (hw : 0 < w) {i : ℕ} (hi : i < t) {e : Bool} {p τ ν : Space}
    (hp : W.region.IsFrame id b p τ ν) (hpi : distSq (2 * i + e.toNat) W.height p < 49 / 256) :
    p 1 = 0 ∧ p 2 < W.height ∧ (∃ l < k (standardFoot i W.height),
      p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 +
        8 / 3 * offset (k (standardFoot i W.height)) l * (W.height - p 2)) ∧
      ∃ x : ℝ, ∃ y > (0 : ℝ), ν = x • τ - EuclideanSpace.single 1 y := by
  have hi' : standardFoot i W.height ∈ W.region.feet := Or.inr ⟨i, hi, rfl⟩
  have h := hfan _ hi'
  rw [if_pos ⟨i, hi, rfl⟩] at h
  obtain ⟨h1, h2, h3, h4⟩ := isFrame_near_standardFoot h hb hw hi' hp hpi
  simp only [neg_one_mul, neg_sub] at h2 h3
  exact ⟨h1, sub_pos.1 h2, h3, h4⟩

/-- At the feet that do not hang from the ceiling all points of the fan are points of the cores. -/
theorem Handlebody.HasFans.mem_trace_lower (hfan : W.HasFans b w k) {i : ℕ} {z : ℝ}
    (hi : standardFoot i z ∈ W.region.feet) (hz : z ≠ W.height) {p : Space}
    (hp : p ∈ W.region.outside) {e : Bool} (hpi : distSq (2 * i + e.toNat) z p < 49 / 256)
    (h1 : p 1 = 0) (h2 : z < p 2) {l : ℕ} (hl : l < k (standardFoot i z))
    (h0 : p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 +
      8 / 3 * offset (k (standardFoot i z)) l * (p 2 - z)) : p ∈ W.region.trace (coreSet b) := by
  have h := hfan _ hi
  rw [if_neg fun ⟨j, hj, h⟩ => hz (standardFoot_inj h).2] at h
  exact mem_trace_coreSet_near_standardFoot h hi hp hpi h1 (by linarith) hl (by rw [one_mul, h0])

/-- At the feet on the ceiling all points of the fan are points of the cores. -/
theorem Handlebody.HasFans.mem_trace_upper (hfan : W.HasFans b w k) {i : ℕ} (hi : i < t) {p : Space}
    (hp : p ∈ W.region.outside) {e : Bool} (hpi : distSq (2 * i + e.toNat) W.height p < 49 / 256)
    (h1 : p 1 = 0) (h2 : p 2 < W.height) {l : ℕ} (hl : l < k (standardFoot i W.height))
    (h0 : p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 +
      8 / 3 * offset (k (standardFoot i W.height)) l * (W.height - p 2)) :
    p ∈ W.region.trace (coreSet b) := by
  have hi' : standardFoot i W.height ∈ W.region.feet := Or.inr ⟨i, hi, rfl⟩
  have h := hfan _ hi'
  rw [if_pos ⟨i, hi, rfl⟩] at h
  exact mem_trace_coreSet_near_standardFoot h hi' hp hpi h1 (by linarith) hl (by
    rw [neg_one_mul, neg_sub, h0])

/-- A leg of a fan moves sideways by at most half of its rise. -/
theorem abs_mul_offset_le {n l : ℕ} (hl : l < n) {y : ℝ} (hy : 0 ≤ y) :
    |8 / 3 * offset n l * y| ≤ y / 2 := by
  have h := abs_offset_lt hl
  rw [abs_mul, abs_mul, abs_of_nonneg hy, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
  nlinarith

include hW in
/-- The drawing of the cores is steep at the feet that do not hang from the ceiling. -/
theorem Handlebody.HasFans.isRadial (hh : 2 ≤ W.height) (hfan : W.HasFans b w k)
    (hb : IsBandFamily (𝓡 3) b) (hw : 0 < w) :
    IsRadial (49 / 256) (2 * (s + m)) (footHeight (2 * s)) (W.region.drawn (coreSet b)) := by
  refine ⟨Region.isCompact_drawn hb.isCompact_coreSet, fun p hp => hp.1.1.1.1, fun p hp j hj => ?_,
    fun p hp j hj hpj => ?_⟩
  · obtain ⟨i, e, rfl⟩ := exists_eq_two_mul_add j
    rw [footHeight_two_mul_add]
    exact ((mem_drawn_iff hW).1 hp).2 i _ e (standardFoot_mem_feet hW (by omega))
  · obtain ⟨i, e, rfl⟩ := exists_eq_two_mul_add j
    rw [footHeight_two_mul_add] at hpj ⊢
    obtain ⟨τ, ν, hf⟩ := (Region.mem_trace_coreSet_iff hb.1).1 hp.1
    obtain ⟨h1, h2, ⟨l, hl, h0⟩, -⟩ := hfan.isFrame_lower hb hw
      (standardFoot_mem_feet hW (by omega)) (by split_ifs <;> intro h <;> linarith) hf hpj
    rw [h0, h1, add_sub_cancel_left, abs_zero]
    exact ⟨abs_mul_offset_le hl (sub_pos.2 h2).le, by linarith⟩

/-- The reflection of the slab turns the distance from a foot on the ceiling into the distance from
the foot below it on the floor. -/
theorem distSq_turnOver (j : ℕ) (h : ℝ) (p : Space) : distSq j 0 (turnOver h p) = distSq j h p := by
  show (p 0 - (j + 1 / 2)) ^ 2 + p 1 ^ 2 + (h - p 2 - 0) ^ 2 = _
  rw [distSq]
  ring

include hW in
/-- The drawing of the cores is steep at the feet on the ceiling. -/
theorem Handlebody.HasFans.isRadial_turnOver (hfan : W.HasFans b w k)
    (hb : IsBandFamily (𝓡 3) b) (hw : 0 < w) :
    IsRadial (49 / 256) (2 * t) (footHeight (2 * t))
      (turnOver W.height '' W.region.drawn (coreSet b)) := by
  refine ⟨(Region.isCompact_drawn hb.isCompact_coreSet).image (contDiff_turnOver _).continuous,
    ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact sub_pos.2 hp.1.1.1.2
  · rintro _ ⟨p, hp, rfl⟩ j hj
    obtain ⟨i, e, rfl⟩ := exists_eq_two_mul_add j
    rw [footHeight_two_mul_add, if_pos (by omega), distSq_turnOver]
    exact ((mem_drawn_iff hW).1 hp).2 i _ e (Or.inr ⟨i, by omega, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩ j hj hpj
    obtain ⟨i, e, rfl⟩ := exists_eq_two_mul_add j
    rw [footHeight_two_mul_add, if_pos (by omega)] at hpj ⊢
    rw [distSq_turnOver] at hpj
    obtain ⟨τ, ν, hf⟩ := (Region.mem_trace_coreSet_iff hb.1).1 hp.1
    obtain ⟨h1, h2, ⟨l, hl, h0⟩, -⟩ := hfan.isFrame_upper hb hw (by omega) hf hpj
    show |p 0 - _| ≤ (W.height - p 2 - 0) / 2 ∧ |p 1| ≤ (W.height - p 2 - 0) / 20
    rw [h0, h1, add_sub_cancel_left, abs_zero, sub_zero]
    exact ⟨abs_mul_offset_le hl (sub_pos.2 h2).le, by linarith⟩

end Standing

end FurtherNotions.RelativeHandlebody

end
