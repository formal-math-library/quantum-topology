import Canon.Lemmas.FurtherTheory.HandleCycles.Curves
import Canon.Lemmas.Surface.CrossOnce

/-!
# Curves of the standard surface that cross the rim of a hole

Near the rim of a hole the standard surface is a band: a point of it is known from its direction
seen from the centre of the hole and from its height, divided by a positive function.  So a set
which near the rim consists of the points in one direction crosses the rim once.

## Main results

* `FurtherTheory.HandleCycles.crossOnce_rim`: the criterion.
* `FurtherTheory.HandleCycles.crossOnce_rim_across`: the curves across a hole cross its rim once.
* `FurtherTheory.HandleCycles.crossOnce_rim_gap`: so do the curves over the gaps beside it.
-/

open Set Topology Surface Surface.StandardModel Surface.StandardCut

noncomputable section

namespace FurtherTheory.HandleCycles

variable {g : ℕ} (k : Fin g) (a b : ℝ)

/-- The point near the rim of the hole `k` in the direction `(a, b)` with coordinates `p`. -/
def nearRim (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let m := √(holeRadius g ^ 2 + p.2 ^ 2 - p.1 ^ 2)
  point₃ (holeCentre g k + a * m - b * p.1) (b * m + a * p.1)
    (p.2 * √(cofactor g k (holeCentre g k + a * m - b * p.1) (b * m + a * p.1)))

/-- The part of the surface in the direction `(a, b)` near the rim. -/
def rimSide : Set (standard g) :=
  {q | 0 < cofactor g k ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) ∧
    0 < a * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) +
      b * (q : EuclideanSpace ℝ (Fin 3)) 1}

/-- The coordinates near the rim. -/
def rimCoord (q : standard g) : ℝ × ℝ :=
  (a * (q : EuclideanSpace ℝ (Fin 3)) 1 - b * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k),
    (q : EuclideanSpace ℝ (Fin 3)) 2 /
      √(cofactor g k ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)))

variable {k a b}

/-- Each coordinate is continuous on the surface. -/
theorem continuous_coord (i : Fin 3) :
    Continuous fun q : standard g => (q : EuclideanSpace ℝ (Fin 3)) i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val

/-- In the small square the radicand is positive. -/
theorem radicand_pos {p : ℝ × ℝ} (hp : p ∈ Metric.ball (0 : ℝ × ℝ) (holeRadius g / 4)) :
    p.2 ^ 2 < holeRadius g ^ 2 / 16 ∧ 0 < holeRadius g ^ 2 + p.2 ^ 2 - p.1 ^ 2 := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
  have h1 := abs_lt.1 hp.1
  have h2 := abs_lt.1 hp.2
  constructor <;> nlinarith

/-- The points near the rim lie on the surface, in their direction, with their coordinates. -/
theorem nearRim_spec (hab : a ^ 2 + b ^ 2 = 1) {p : ℝ × ℝ}
    (hp : p ∈ Metric.ball (0 : ℝ × ℝ) (holeRadius g / 4)) :
    ∃ h : nearRim k a b p ∈ standard g,
      (⟨_, h⟩ : standard g) ∈ rimSide k a b ∧ rimCoord k a b ⟨_, h⟩ = p ∧
      hole g k (nearRim k a b p 0) (nearRim k a b p 1) = p.2 ^ 2 := by
  obtain ⟨h2, hm⟩ := radicand_pos hp
  have hs := Real.sq_sqrt hm.le
  have hpos := Real.sqrt_pos.2 hm
  set m := √(holeRadius g ^ 2 + p.2 ^ 2 - p.1 ^ 2) with hmdef
  have hh : hole g k (holeCentre g k + a * m - b * p.1) (b * m + a * p.1) = p.2 ^ 2 := by
    rw [hole_eq]
    linear_combination (m ^ 2 + p.1 ^ 2) * hab + hs
  have hc : 0 < cofactor g k (holeCentre g k + a * m - b * p.1) (b * m + a * p.1) :=
    cofactor_pos (by rw [hh]; nlinarith [sq_nonneg (holeRadius g)])
  have e0 : nearRim k a b p 0 = holeCentre g k + a * m - b * p.1 := rfl
  have e1 : nearRim k a b p 1 = b * m + a * p.1 := rfl
  have e2 : nearRim k a b p 2 =
      p.2 * √(cofactor g k (holeCentre g k + a * m - b * p.1) (b * m + a * p.1)) := rfl
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · change nearRim k a b p 2 ^ 2 = profile g (nearRim k a b p 0) (nearRim k a b p 1)
    rw [e0, e1, e2, profile_eq_hole_mul_cofactor k, hh, mul_pow, Real.sq_sqrt hc.le]
  · change 0 < cofactor g k (nearRim k a b p 0) (nearRim k a b p 1)
    rwa [e0, e1]
  · change 0 < a * (nearRim k a b p 0 - holeCentre g k) + b * nearRim k a b p 1
    rw [e0, e1]
    have : a * (holeCentre g k + a * m - b * p.1 - holeCentre g k) + b * (b * m + a * p.1) = m := by
      linear_combination m * hab
    rwa [this]
  · refine Prod.ext ?_ ?_
    · change a * nearRim k a b p 1 - b * (nearRim k a b p 0 - holeCentre g k) = p.1
      rw [e0, e1]
      linear_combination p.1 * hab
    · change nearRim k a b p 2 / √(cofactor g k (nearRim k a b p 0) (nearRim k a b p 1)) = p.2
      rw [e0, e1, e2, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hc).ne']
  · rw [e0, e1, hh]

/-- A point near the rim is known from its coordinates. -/
theorem nearRim_rimCoord (hab : a ^ 2 + b ^ 2 = 1) {q : standard g} (hq : q ∈ rimSide k a b) :
    nearRim k a b (rimCoord k a b q) = q := by
  obtain ⟨hc, hd⟩ := hq
  have hq2 : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
      profile g ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) := q.2
  rw [profile_eq_hole_mul_cofactor k] at hq2
  have hs := Real.sqrt_pos.2 hc
  have h2 : (rimCoord k a b q).2 ^ 2 = hole g k ((q : EuclideanSpace ℝ (Fin 3)) 0)
      ((q : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [rimCoord, div_pow, Real.sq_sqrt hc.le, hq2, mul_div_cancel_right₀ _ hc.ne']
  have hm : √(holeRadius g ^ 2 + (rimCoord k a b q).2 ^ 2 - (rimCoord k a b q).1 ^ 2) =
      a * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) +
        b * (q : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [h2, hole_eq, ← Real.sqrt_sq hd.le, rimCoord]
    congr 1
    linear_combination (-((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) ^ 2 -
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) * hab
  have e0 : holeCentre g k + a * (a * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) +
      b * (q : EuclideanSpace ℝ (Fin 3)) 1) - b * (rimCoord k a b q).1 =
      (q : EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [rimCoord]
    linear_combination ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) * hab
  have e1 : b * (a * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) +
      b * (q : EuclideanSpace ℝ (Fin 3)) 1) + a * (rimCoord k a b q).1 =
      (q : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [rimCoord]
    linear_combination (q : EuclideanSpace ℝ (Fin 3)) 1 * hab
  rw [nearRim]
  simp only [hm, e0, e1]
  refine Eq.trans ?_ (point₃_eta (q : EuclideanSpace ℝ (Fin 3)))
  rw [rimCoord, div_mul_cancel₀ _ hs.ne']

/-- The side of the rim is open. -/
theorem isOpen_rimSide : IsOpen (rimSide k a b) :=
  (isOpen_lt continuous_const
    (continuous_cofactor k (continuous_coord 0) (continuous_coord 1))).inter
    (isOpen_lt continuous_const ((continuous_const.mul
      ((continuous_coord 0).sub continuous_const)).add (continuous_const.mul (continuous_coord 1))))

/-- The coordinates are continuous on the side of the rim. -/
theorem continuousOn_rimCoord : ContinuousOn (rimCoord k a b) (rimSide k a b) := by
  refine ContinuousOn.prodMk (((continuous_const.mul (continuous_coord 1)).sub (continuous_const.mul
    ((continuous_coord 0).sub continuous_const))).continuousOn) ?_
  exact (continuous_coord 2).continuousOn.div
    (continuous_cofactor k (continuous_coord 0) (continuous_coord 1)).sqrt.continuousOn
    fun q hq => (Real.sqrt_pos.2 hq.1).ne'

/-- The map of the plane to the surface near the rim is continuous. -/
theorem continuous_nearRim : Continuous (nearRim k a b) := by
  have hm : Continuous fun p : ℝ × ℝ => √(holeRadius g ^ 2 + p.2 ^ 2 - p.1 ^ 2) := by fun_prop
  have hx : Continuous fun p : ℝ × ℝ =>
      holeCentre g k + a * √(holeRadius g ^ 2 + p.2 ^ 2 - p.1 ^ 2) - b * p.1 := by fun_prop
  have hy : Continuous fun p : ℝ × ℝ =>
      b * √(holeRadius g ^ 2 + p.2 ^ 2 - p.1 ^ 2) + a * p.1 := by fun_prop
  exact continuous_point₃ hx hy (continuous_snd.mul (continuous_cofactor k hx hy).sqrt)

/-- **Crossing the rim of a hole.**  A set that near the rim consists of the points in the
direction `(a, b)` and has no other point on the rim crosses the rim once. -/
theorem crossOnce_rim (hab : a ^ 2 + b ^ 2 = 1) {B : Set (standard g)}
    (hB : ∀ q ∈ rimSide k a b, hole g k ((q : EuclideanSpace ℝ (Fin 3)) 0)
      ((q : EuclideanSpace ℝ (Fin 3)) 1) < holeRadius g ^ 2 → (q ∈ B ↔ (rimCoord k a b q).1 = 0))
    (hBr : rim g k ∩ B ⊆ rimSide k a b) : CrossOnce (rim g k) B := by
  have hr := holeRadius_pos k
  have hr4 : 0 < holeRadius g / 4 := by linarith
  let φ (p : ℝ × ℝ) : standard g :=
    ⟨_, (nearRim_spec (k := k) hab (planeShrink_mem_ball hr4 p)).1⟩
  have hφ := fun p => (nearRim_spec (k := k) hab (planeShrink_mem_ball hr4 p)).2
  have hφi : Function.Injective φ := fun p p' h => (isOpenEmbedding_planeShrink hr4).injective
    ((hφ p).2.1.symm.trans ((congrArg (rimCoord k a b) h).trans (hφ p').2.1))
  have hφo : IsOpenEmbedding φ := by
    refine .of_continuous_injective_isOpenMap (Continuous.subtype_mk
      (continuous_nearRim.comp (isOpenEmbedding_planeShrink hr4).continuous) _) hφi fun U hU => ?_
    have : φ '' U = rimSide k a b ∩
        rimCoord k a b ⁻¹' (planeShrink (holeRadius g / 4) '' U) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hφ p).1, p, hp, (hφ p).2.1.symm⟩
      · rintro ⟨hq, p, hp, hpq⟩
        refine ⟨p, hp, Subtype.ext ?_⟩
        change nearRim k a b (planeShrink (holeRadius g / 4) p) = q
        rw [hpq, nearRim_rimCoord hab hq]
    rw [this]
    exact continuousOn_rimCoord.isOpen_inter_preimage isOpen_rimSide
      ((isOpenEmbedding_planeShrink hr4).isOpenMap U hU)
  have hrim : ∀ q ∈ rimSide k a b, q ∈ rim g k ↔ (rimCoord k a b q).2 = 0 := fun q hq => by
    have hq2 : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
        profile g ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) := q.2
    rw [profile_eq_hole_mul_cofactor k] at hq2
    rw [rimCoord, div_eq_zero_iff, or_iff_left (Real.sqrt_pos.2 hq.1).ne']
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [h, zero_pow two_ne_zero, eq_comm, mul_eq_zero, or_iff_left hq.1.ne', hole_eq] at hq2
    linarith
  have hsmall : ∀ p, hole g k ((φ p : EuclideanSpace ℝ (Fin 3)) 0)
      ((φ p : EuclideanSpace ℝ (Fin 3)) 1) < holeRadius g ^ 2 := fun p => by
    have h := (radicand_pos (planeShrink_mem_ball hr4 p)).1
    rw [show hole g k ((φ p : EuclideanSpace ℝ (Fin 3)) 0)
      ((φ p : EuclideanSpace ℝ (Fin 3)) 1) = _ from (hφ p).2.2]
    nlinarith
  have h0 : ∀ q ∈ rimSide k a b, rimCoord k a b q = 0 → q = φ (0, 0) := fun q hq h => by
    refine Subtype.ext ?_
    change _ = nearRim k a b (planeShrink (holeRadius g / 4) (0, 0))
    rw [← nearRim_rimCoord hab hq, h]
    exact congrArg _ (planeShrink_zero _).symm
  have hφ0 : rimCoord k a b (φ (0, 0)) = 0 := (hφ _).2.1.trans (planeShrink_zero _)
  refine ⟨φ, hφo, Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨?_, ?_⟩), ?_, ?_⟩
  · have hqs := hBr hq
    have hq2 := (hrim q hqs).1 hq.1
    refine h0 q hqs (Prod.ext ((hB q hqs ?_).1 hq.2) hq2)
    rw [hole_eq, hq.1.2]
    nlinarith
  · exact (hrim _ (hφ _).1).2 (congrArg Prod.snd hφ0)
  · exact (hB _ (hφ _).1 (hsmall _)).2 (congrArg Prod.fst hφ0)
  · ext p
    rw [mem_preimage, hrim _ (hφ p).1, show rimCoord k a b (φ p) = _ from (hφ p).2.1]
    exact planeShrink_snd_eq_zero hr4 p
  · ext p
    rw [mem_preimage, hB _ (hφ p).1 (hsmall p), show rimCoord k a b (φ p) = _ from (hφ p).2.1]
    exact planeShrink_fst_eq_zero hr4 p

/-- On the rim a point has a distance from the centre. -/
theorem rim_spec {q : standard g} (hq : q ∈ rim g k) :
    0 < cofactor g k ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine cofactor_pos ?_
  rw [hole_eq, hq.2]
  nlinarith [sq_pos_of_pos (holeRadius_pos k)]

/-- The curve across a hole crosses the rim of this hole once. -/
theorem crossOnce_rim_across (k : Fin g) {s : ℝ} (hs : s ^ 2 = 1) :
    CrossOnce (rim g k) (across g k s) := by
  have hs0 : s ≠ 0 := fun h => by norm_num [h] at hs
  refine crossOnce_rim (a := 0) (b := s) (by rw [hs]; norm_num) (fun q hq _ => ?_) fun q hq => ?_
  · have h := hq.2
    rw [zero_mul, zero_add] at h
    rw [rimCoord, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, or_iff_right hs0, sub_eq_zero]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩
  · exact ⟨rim_spec hq.1, by rw [zero_mul, zero_add]; exact hq.2.2⟩

/-- The curve over the gap before a hole crosses the rim of this hole once. -/
theorem crossOnce_rim_gap (k : Fin g) : CrossOnce (rim g k) (gap g k) := by
  have hr := holeRadius_pos k
  have h6 := two_div_eq k
  refine crossOnce_rim (a := -1) (b := 0) (by norm_num) (fun q hq hh => ?_) fun q hq => ?_
  · have h := hq.2
    have e : (rimCoord k (-1) 0 q).1 = 0 ↔ (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      simp [rimCoord]
    rw [e]
    refine ⟨fun h' => h'.1, fun h' => ⟨h', ?_, by linarith⟩⟩
    rw [hole_eq, h'] at hh
    nlinarith
  · exact ⟨rim_spec hq.1, by have := hq.2.2.2; linarith⟩

/-- The curve over the gap before a hole crosses the rim of the hole before once. -/
theorem crossOnce_rim_pred_gap {k l : Fin g} (hl : (l : ℕ) + 1 = k) :
    CrossOnce (rim g l) (gap g k) := by
  have hr := holeRadius_pos k
  have h6 := two_div_eq k
  have hlk := holeCentre_pred hl
  refine crossOnce_rim (a := 1) (b := 0) (by norm_num) (fun q hq hh => ?_) fun q hq => ?_
  · have h := hq.2
    have e : (rimCoord l 1 0 q).1 = 0 ↔ (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      simp [rimCoord]
    rw [e]
    refine ⟨fun h' => h'.1, fun h' => ⟨h', by linarith, ?_⟩⟩
    rw [hole_eq, h', hlk] at hh
    nlinarith
  · exact ⟨rim_spec hq.1, by have := hq.2.2.1; linarith⟩

/-! ### Disjoint curves -/

/-- Two centres are six radii apart. -/
theorem six_radius_le {k l : Fin g} (h : k < l) :
    holeCentre g k + 6 * holeRadius g ≤ holeCentre g l := by
  have hl := Fin.lt_def.1 h
  have h1 := holeCentre_le_of_le (show k ≤ (⟨l - 1, by omega⟩ : Fin g) from Fin.le_def.2 (by
    simp; omega))
  have h2 := holeCentre_pred (k := l) (l := ⟨l - 1, by omega⟩) (by simp; omega)
  rw [two_div_eq k] at h2
  linarith

/-- Two centres are six radii apart. -/
theorem six_radius_le_abs {k l : Fin g} (h : k ≠ l) :
    6 * holeRadius g ≤ |holeCentre g k - holeCentre g l| := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [abs_sub_comm]
    exact (by linarith [six_radius_le h] : _ ≤ _).trans (le_abs_self _)
  · exact (by linarith [six_radius_le h] : _ ≤ _).trans (le_abs_self _)

/-- The rims are disjoint. -/
theorem disjoint_rim {k l : Fin g} (h : k ≠ l) : Disjoint (rim g k) (rim g l) :=
  disjoint_left.2 fun q hk hl => by
    have h1 := rim_spec hk
    have h2 : hole g l ((q : EuclideanSpace ℝ (Fin 3)) 0)
        ((q : EuclideanSpace ℝ (Fin 3)) 1) ≤ 0 := by
      rw [hole_eq, hl.2, sub_self]
    have h3 := hole_pos_of_hole_nonpos h.symm h2
    rw [hole_eq, hk.2, sub_self] at h3
    exact h3.false

/-- Curves across different holes are disjoint. -/
theorem disjoint_across {k l : Fin g} (h : k ≠ l) (s t : ℝ) :
    Disjoint (across g k s) (across g l t) :=
  disjoint_left.2 fun q hk hl => by
    have := six_radius_le_abs h
    rw [← hk.1, ← hl.1, sub_self, abs_zero] at this
    linarith [holeRadius_pos k]

/-- The two curves across a hole are disjoint. -/
theorem disjoint_across_neg (k : Fin g) (s : ℝ) : Disjoint (across g k s) (across g k (-s)) :=
  disjoint_left.2 fun q hk hl => by linarith [hk.2, hl.2]

/-- A curve across a hole misses the rims of the others. -/
theorem disjoint_across_rim {k l : Fin g} (h : k ≠ l) (s : ℝ) :
    Disjoint (across g k s) (rim g l) :=
  disjoint_left.2 fun q hk hl => by
    have h1 := six_radius_le_abs h
    have h2 := hl.2
    have hr := holeRadius_pos k
    rw [hk.1, ← sq_abs] at h2
    nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 1)]

/-- A curve across a hole misses the curves over the gaps. -/
theorem disjoint_across_gap (k l : Fin g) (s : ℝ) : Disjoint (across g k s) (gap g l) :=
  disjoint_left.2 fun q hk hl => by
    have := hk.2
    rw [hl.1, mul_zero] at this
    exact this.false

/-- Curves over different gaps are disjoint. -/
theorem disjoint_gap {k l : Fin g} (h : k ≠ l) : Disjoint (gap g k) (gap g l) := by
  wlog hkl : k < l generalizing k l
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hkl) h.symm)).symm
  refine disjoint_left.2 fun q hk hl => ?_
  have h1 := six_radius_le hkl
  have h2 := hl.2.1
  rw [two_div_eq k] at h2
  linarith [hk.2.2]

/-- The curve over the gap before a hole misses all rims but those beside it. -/
theorem disjoint_gap_rim {k l : Fin g} (h : k ≠ l) (h' : (l : ℕ) + 1 ≠ k) :
    Disjoint (gap g k) (rim g l) := by
  refine disjoint_left.2 fun q hk hl => ?_
  have hr := holeRadius_pos k
  have h2 := hk.2.1
  have h3 := hl.2
  rw [two_div_eq k] at h2
  rw [hk.1] at h3
  rcases lt_or_gt_of_ne h with hkl | hkl
  · have h1 := six_radius_le hkl
    nlinarith [hk.2.2]
  · have hkl' := Fin.lt_def.1 hkl
    have h1 := six_radius_le (show l < (⟨k - 1, by omega⟩ : Fin g) from Fin.lt_def.2 (by
      simp; omega))
    have h4 := holeCentre_pred (k := k) (l := ⟨k - 1, by omega⟩) (by simp; omega)
    rw [two_div_eq k] at h4
    nlinarith

end FurtherTheory.HandleCycles

end
