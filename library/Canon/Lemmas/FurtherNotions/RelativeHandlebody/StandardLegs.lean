/-
The legs of the standard form of a relative 2-handlebody are the strands through its 1-handles.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardStrands

/-!
# The legs of the standard form

The legs of a relative 2-handlebody in standard form, drawn outside the feet, are the two halves of
the strands that run through its 1-handles.

## Main results

* `FurtherNotions.RelativeHandlebody.mem_iUnion_strandStrip_iff`
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s m t : ℕ} {k : ℕ → ℕ} {h ε : ℝ}

/-- The lower legs depend only on the numbers of strands through the `m` standing handles. -/
theorem lowerLegs_congr {k' : ℕ → ℕ} (h : ∀ i < m, k i = k' i) (ε : ℝ) :
    lowerLegs s m k ε = lowerLegs s m k' ε := by
  ext p
  refine and_congr_right fun _ => or_congr_right (exists_congr fun i =>
    and_congr_right fun hi => ?_)
  rw [h i hi]

/-- The height of a point over the feet of a 1-handle, or its depth below them for a handle on the
ceiling. -/
def Stand.rise (h : ℝ) (e : Stand s m t) (p : Space) : ℝ :=
  e.side * (p 2 - e.level h)

/-- The leg of a strand at the foot `b` of its 1-handle. -/
def strandLeg (h ε : ℝ) (σ : Strand s m t k) (b : Bool) : Set Space :=
  {p | 0 < σ.1.rise h p ∧ σ.1.rise h p ≤ σ.1.reach ∧ |p 1| ≤ ε * spread (σ.1.rise h p) ∧
    p 0 = ((2 * σ.1.number + b.toNat : ℕ) : ℝ) + 1 / 2 +
      (if b then -1 else 1) * (σ.shift * spread (σ.1.rise h p))}

/-- The legs on the two feet of a standard handle, with the strands numbered from the left on one
foot and from the right on the other. -/
theorem mem_legs_iff {i n : ℕ} {p : Space} : p ∈ legs i n ε ↔ ∃ (j : Fin n) (b : Bool),
    0 < p 2 ∧ |p 1| ≤ ε * spread (p 2) ∧ p 0 = ((2 * i + b.toNat : ℕ) : ℝ) + 1 / 2 +
      (if b then -1 else 1) * (offset n j * spread (p 2)) := by
  constructor
  · rintro ⟨h1, h2, j, hj, h3 | h3⟩
    · refine ⟨⟨j, hj⟩, false, h1, h2, h3.trans ?_⟩
      simp
    · refine ⟨⟨n - 1 - j, by omega⟩, true, h1, h2, h3.trans ?_⟩
      simp only [offset_rev hj, Bool.toNat_true, if_true]
      push_cast
      ring
  · rintro ⟨j, b, h1, h2, h3⟩
    cases b
    · exact ⟨h1, h2, j, j.2, Or.inl (h3.trans (by simp))⟩
    · refine ⟨h1, h2, n - 1 - j, by omega, Or.inr (h3.trans ?_)⟩
      simp only [offset_rev j.2, Bool.toNat_true, if_true]
      push_cast
      ring

namespace Stand

/-- Over a handle on the floor a point rises by its height. -/
theorem rise_floor (i : Fin s) (p : Space) : rise h (.inl i : Stand s m t) p = p 2 := by
  simp [rise, side, level]

/-- Over a standing handle a point rises by its height less `1 / 2`. -/
theorem rise_standing (i : Fin m) (p : Space) :
    rise h (.inr (.inl i) : Stand s m t) p = raise (-1 / 2) p 2 := by
  simp [rise, side, level, raise]
  ring

/-- Below a handle on the ceiling the depth of a point is measured from the ceiling. -/
theorem rise_ceiling (i : Fin t) (p : Space) :
    rise h (.inr (.inr i) : Stand s m t) p = h - p 2 := by
  simp [rise, side, level]

end Stand

/-- The legs of the standard form belong to the strands through the 1-handles. -/
theorem mem_legs_union_iff {p : Space} : p ∈ lowerLegs s m k ε ∪ upperLegs t h ε ↔
    ∃ (σ : Strand s m t k) (b : Bool), p ∈ strandLeg h ε σ b := by
  have h0 : ∀ z : ℝ, raise z p 0 = p 0 ∧ raise z p 1 = p 1 ∧ raise z p 2 = p 2 + z := fun z => by
    simp [raise]
  constructor
  · rintro (⟨h1, ⟨i, hi, h2⟩ | ⟨i, hi, h2⟩⟩ | ⟨h1, i, hi, h2⟩)
    · obtain ⟨j, b, h3, h4, h5⟩ := mem_legs_iff.1 h2
      refine ⟨⟨.inl ⟨i, hi⟩, j⟩, b, ?_⟩
      simp only [strandLeg, mem_ofPred_eq, Stand.rise_floor]
      exact ⟨h3, h1, h4, h5⟩
    · obtain ⟨j, b, h3, h4, h5⟩ := mem_legs_iff.1 h2
      refine ⟨⟨.inr (.inl ⟨i, hi⟩), j⟩, b, ?_⟩
      simp only [strandLeg, mem_ofPred_eq, Stand.rise_standing]
      rw [(h0 _).1] at h5
      rw [(h0 _).2.1] at h4
      exact ⟨h3, by
        rw [(h0 _).2.2, Stand.reach]
        linarith, h4, h5⟩
    · obtain ⟨j, b, h3, h4, h5⟩ := mem_legs_iff.1 h2
      refine ⟨⟨.inr (.inr ⟨i, hi⟩), j⟩, b, ?_⟩
      simp only [strandLeg, mem_ofPred_eq, Stand.rise_ceiling]
      exact ⟨h3, by
        rw [Stand.reach]
        linarith, h4, h5⟩
  · rintro ⟨⟨i | i | i, j⟩, b, h1, h2, h3, h4⟩
    · rw [Stand.rise_floor] at h1 h2 h3 h4
      exact Or.inl ⟨h2, Or.inl ⟨i, i.2, mem_legs_iff.2 ⟨j, b, h1, h3, h4⟩⟩⟩
    · rw [Stand.rise_standing] at h1 h2 h3 h4
      refine Or.inl ⟨?_, Or.inr ⟨i, i.2, mem_legs_iff.2 ⟨j, b, h1, ?_, ?_⟩⟩⟩
      · rw [(h0 _).2.2, Stand.reach] at h2
        linarith
      · rwa [(h0 _).2.1]
      · rwa [(h0 _).1]
    · rw [Stand.rise_ceiling] at h1 h2 h3 h4
      refine Or.inr ⟨?_, i, i.2, mem_legs_iff.2 ⟨j, b, h1, h3, h4⟩⟩
      rw [Stand.reach] at h2
      linarith

/-- The coordinates of a point of a cable. -/
theorem standCable_apply (e : Stand s m t) (b : Bool) (q : (ℝ × ℝ) × ℝ) :
    e.rise h (standCable h e b q) = cableHeight q ∧
    standCable h e b q 1 = q.1.2 * spread (cableHeight q) ∧
    standCable h e b q 0 = ((2 * e.number + b.toNat : ℕ) : ℝ) + 1 / 2 +
      (if b then -1 else 1) * (q.1.1 * spread (cableHeight q)) := by
  refine ⟨standardFoot_cableRay_apply_two e.sq_side _ _ b, ?_, ?_⟩
  · cases b <;> simp [standCable, standardFoot, cableRay]
  · rw [standCable, standardFoot_apply_zero]
    simp only [cableRay, Matrix.cons_val_zero]
    ring

/-- At the parameter `e.depth` a cable has the height `e.reach`, that of the ends of the legs. -/
theorem cableHeight_depth (e : Stand s m t) (x : ℝ × ℝ) : cableHeight (x, e.depth) = e.reach := by
  have := e.reach_mem.1
  rw [cableHeight_of_ge (by simp only [Stand.depth]; linarith), Stand.depth]
  ring

/-- The points of the cable up to the parameter `depth` near the place of a strand lie on the leg
of the strand. -/
theorem standCable_mem_strandLeg (σ : Strand s m t k) (b : Bool) {y u : ℝ} (hy : |y| ≤ ε)
    (hu : -1 < u) (hu' : u ≤ σ.1.depth) :
    standCable h σ.1 b ((σ.shift, y), u) ∈ strandLeg h ε σ b := by
  obtain ⟨h1, h2, h3⟩ := standCable_apply (h := h) σ.1 b ((σ.shift, y), u)
  have h4 : 0 < cableHeight ((σ.shift, y), u) := cableHeight_pos hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [h1]
  · rw [h1, ← cableHeight_depth σ.1 (σ.shift, y)]
    exact (strictMono_cableHeight _).monotone hu'
  · rw [h1, h2, abs_mul, abs_of_pos (spread_pos h4)]
    exact mul_le_mul_of_nonneg_right hy (spread_pos h4).le
  · rw [h1, h3]

/-- The points of the legs outside the feet are points of the cables. -/
theorem exists_standCable_eq (hh : 2 < h) {σ : Strand s m t k} {b : Bool} {p : Space}
    (hp : p ∈ (standingBase s m t hh).region.outside) (hleg : p ∈ strandLeg h ε σ b) :
    ∃ y u, |y| ≤ ε ∧ -1 < u ∧ u ≤ σ.1.depth ∧ p = standCable h σ.1 b ((σ.shift, y), u) := by
  obtain ⟨h1, h2, h3, h4⟩ := hleg
  set ζ := σ.1.rise h p with hζ
  have hs := spread_pos h1
  set y := p 1 / spread ζ with hy
  have h5 : p 1 = y * spread ζ := (div_mul_cancel₀ _ hs.ne').symm
  have key : ∀ u, cableHeight ((σ.shift, y), u) = ζ →
      p = standCable h σ.1 b ((σ.shift, y), u) := fun u hu => by
    obtain ⟨e1, e2, e3⟩ := standCable_apply (h := h) σ.1 b ((σ.shift, y), u)
    rw [hu] at e1 e2 e3
    ext j
    fin_cases j
    · exact h4.trans e3.symm
    · exact h5.trans e2.symm
    · have h6 := σ.1.sq_side
      have h7 : σ.1.side * (p 2 - standCable h σ.1 b ((σ.shift, y), u) 2) = 0 := by
        rw [Stand.rise] at hζ e1
        linear_combination hζ.symm - e1
      rcases mul_eq_zero.1 h7 with h8 | h8
      · rw [h8] at h6
        norm_num at h6
      · exact sub_eq_zero.1 h8
  have hlow : cableHeight ((σ.shift, y), -1) < ζ := by
    by_contra hle
    have hL := one_le_coneLength (σ.shift, y)
    have hL' : 0 < 8 * coneLength (σ.shift, y) := by positivity
    rw [not_lt, cableHeight_of_le (by norm_num), le_div_iff₀ hL'] at hle
    have hpos : 0 < ζ * (8 * coneLength (σ.shift, y)) := mul_pos h1 hL'
    have hu := (Real.logb_le_iff_le_rpow one_lt_two hpos).2 hle
    have hu1 : ((σ.shift, y), Real.logb 2 (ζ * (8 * coneLength (σ.shift, y)))).2 ≤ 1 :=
      hu.trans (by norm_num)
    have h6 := key (Real.logb 2 (ζ * (8 * coneLength (σ.shift, y)))) <| by
      rw [cableHeight_of_le hu1, Real.rpow_logb two_pos (by norm_num) hpos]
      exact mul_div_cancel_right₀ _ hL'.ne'
    refine hp.2 (mem_biUnion (mem_feet_iff.2 ⟨σ.1, rfl⟩) (mem_iUnion.2 ⟨b, _, ?_, h6.symm⟩))
    rw [mem_closedBall_zero_iff, norm_cableRay_of_le σ.1.sq_side hu1,
      Real.rpow_logb two_pos (by norm_num) hpos]
    refine hle.trans_eq ?_
    rw [Real.rpow_neg_one]
    norm_num
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (f := fun u => cableHeight ((σ.shift, y), u))
    (show (-1 : ℝ) ≤ σ.1.depth by have := σ.1.reach_mem.1; rw [Stand.depth]; linarith)
    (contDiff_cableHeight.continuous.comp (by fun_prop)).continuousOn
    ⟨hlow.le, h2.trans_eq (cableHeight_depth σ.1 _).symm⟩
  refine ⟨y, u, ?_, hu.1.lt_of_ne ?_, hu.2, key u hu'⟩
  · rw [hy, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact h3
  · rintro rfl
    exact hlow.ne hu'

/-- The parameter `depth` of a 1-handle lies between `5 / 4` and `2`. -/
theorem Stand.depth_mem (e : Stand s m t) : e.depth ∈ Ico (5 / 4 : ℝ) 2 := by
  have := e.reach_mem
  constructor <;> simp only [Stand.depth] <;> linarith [this.1, this.2]

/-- The strand `σ` lies in the domain of its cable. -/
theorem Strand.mem_cableDomain (σ : Strand s m t k) (y : ℝ) {u : ℝ} (hu : -1 < u)
    (hu' : u ≤ σ.1.depth) : ((σ.shift, y), u) ∈ cableDomain :=
  ⟨σ.abs_shift_lt.trans (by norm_num), hu, hu'.trans_lt σ.1.depth_mem.2⟩

/-- Every point of the strip of a strand is drawn at one of the two feet. -/
theorem exists_strandStrip_eq (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
    (σ : Strand s m t k) {x : ℝ} (hx : x ∈ Icc 0 (2 * σ.1.depth)) (r : ℝ) :
    ∃ (b : Bool) (u : ℝ), 0 ≤ u ∧ u ≤ σ.1.depth ∧
      x = (if b then σ.1.depth + u else σ.1.depth - u) ∧ strandStrip hh x₀ ε σ (x, r) =
        (standingBase s m t hh).region.point x₀
          (standCable h σ.1 b ((σ.shift, -(ε * r)), u)) := by
  rw [strandStrip, Region.cableChart]
  split_ifs with h0
  · exact ⟨false, _, h0, by linarith [hx.1], by simp, rfl⟩
  · exact ⟨true, _, by simpa using (not_le.1 h0).le, by linarith [hx.2], by simp, rfl⟩

/-- **The legs of the standard form are the strands through the 1-handles.** -/
theorem mem_iUnion_strandStrip_iff (hh : 2 < h) (hε : 0 < ε)
    (x₀ : (standingBase s m t hh).region.Front) {p : Space}
    (hp : p ∈ (standingBase s m t hh).region.outside) :
    (standingBase s m t hh).region.point x₀ p ∈ ⋃ σ : Strand s m t k,
        strandStrip hh x₀ ε σ '' (Icc 0 (2 * σ.1.depth) ×ˢ Icc (-1) 1) ↔
      p ∈ lowerLegs s m k ε ∪ upperLegs t h ε := by
  rw [mem_legs_union_iff, mem_iUnion]
  refine exists_congr fun σ => ?_
  have hc := isCable_stand hh σ.1
  have hd := σ.1.depth_mem
  constructor
  · rintro ⟨⟨x, r⟩, ⟨hx, hr⟩, h1⟩
    have hy : |-(ε * r)| ≤ ε := by
      rw [abs_neg, abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (abs_le.2 hr)
    obtain ⟨b, u, hu, hu', -, h2⟩ := exists_strandStrip_eq (ε := ε) hh x₀ σ hx r
    rw [h1] at h2
    have hq := σ.mem_cableDomain (-(ε * r)) (by linarith) hu'
    have h2' := (Region.point_eq_point_iff hp (hc.mem_outside b _ hq)).1 h2
    obtain h3 | ⟨h3, h4⟩ := (hc.rel_iff b _ hq p).1 h2'.symm
    · exact ⟨b, h3 ▸ standCable_mem_strandLeg σ b hy (by linarith) hu'⟩
    · exact ⟨!b, h4 ▸ standCable_mem_strandLeg σ (!b) hy (neg_lt_neg h3) (by linarith)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨y, u, hy, hu, hu', rfl⟩ := exists_standCable_eq hh hp hb
    have h1 := hc.cableChart_cableTurn x₀ b (σ.mem_cableDomain y hu hu')
    have hy' : -(ε * -(y / ε)) = y := by
      field_simp
    refine ⟨(σ.1.depth - (Region.cableTurn b ((σ.shift, y), u)).2, -(y / ε)), ⟨?_, ?_⟩, ?_⟩
    · cases b <;> constructor <;> simp only [Region.cableTurn] <;> linarith [hd.1]
    · refine abs_le.1 ?_
      rw [abs_neg, abs_div, abs_of_pos hε]
      exact (div_le_one hε).2 hy
    · refine Eq.trans ?_ h1
      rw [strandStrip, hy', sub_sub_cancel]
      cases b <;> rfl

end FurtherNotions.RelativeHandlebody

end
