/-
The cells in the tip of a sided finger.
-/
import Canon.Lemmas.FloerAnalysis.BP.SidedFinger
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.PlanePolygon
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.PolygonEuler

/-!
# The cells in the tip of a sided finger

The verticals of a sided finger cut the tip into slabs.  The first has the two common points of
the round circles as corners and, unless it is the only one, two points on the first vertical; the
middle ones are squares and the last is a bigon.  So the tip has Euler measure one half.

## Main definitions

* `FloerAnalysis.BP.IsTipGap`: neighbouring verticals, with `-1` and `2` for the ends.
* `FloerAnalysis.BP.tipSlab`: the part of the tip between two verticals.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_tipSlab`: the slabs are squares and a bigon.
* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_of_mem_fingerTip`: so are the regions in the tip.
* `FloerAnalysis.BP.IsSidedFinger.eulerMeasure_fingerTip`: the Euler measure of the tip.
-/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery

/-- Two neighbours among the points of `C` and the ends `-1` and `2`. -/
structure IsTipGap (C : Finset ℝ) (a b : ℝ) : Prop where
  left : a = -1 ∨ a ∈ C
  right : b = 2 ∨ b ∈ C
  lt : a < b
  notMem : ∀ c ∈ C, c ∉ Ioo a b

/-- The part of the tip over an interval. -/
def tipSlab (a b : ℝ) : Set ℂ :=
  {z ∈ fingerTip | z.re ∈ Ioo a b}

/-- The tip by coordinates. -/
theorem mem_fingerTip_iff {z : ℂ} :
    z ∈ fingerTip ↔ (z.re - 1 / 2) ^ 2 + z.im ^ 2 < 1 ∧ 1 < (z.re + 1 / 2) ^ 2 + z.im ^ 2 := by
  rw [fingerTip, Set.mem_sdiff, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.1, mem_balls_real.2.1, not_le,
    sub_neg_eq_add]

/-- The two circles by coordinates. -/
theorem mem_spheres_iff {z : ℂ} :
    (z ∈ sphere (-(1 / 2) : ℂ) 1 ↔ (z.re + 1 / 2) ^ 2 + z.im ^ 2 = 1) ∧
      (z ∈ sphere (1 / 2 : ℂ) 1 ↔ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1) := by
  rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.2.2, mem_balls_real.2.2,
    sub_neg_eq_add]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A vertical meets the right round circle in two points. -/
theorem verticalPair_spec {c : ℝ} (hc : (c - 1 / 2) ^ 2 < 1) :
    {z : ℂ | z.re = c ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1} =
        {⟨c, √(1 - (c - 1 / 2) ^ 2)⟩, ⟨c, -√(1 - (c - 1 / 2) ^ 2)⟩} ∧
      {z : ℂ | z.re = c ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1}.ncard = 2 := by
  set y := √(1 - (c - 1 / 2) ^ 2)
  have hy : y ^ 2 = 1 - (c - 1 / 2) ^ 2 := Real.sq_sqrt (by linarith)
  have hy0 : 0 < y := Real.sqrt_pos.2 (by linarith)
  have he : {z : ℂ | z.re = c ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1} = {⟨c, y⟩, ⟨c, -y⟩} := by
    ext z
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Complex.ext_iff]
    constructor
    · rintro ⟨rfl, h⟩
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 (show z.im ^ 2 = y ^ 2 by linarith)).imp (⟨rfl, ·⟩)
        (⟨rfl, ·⟩)
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> rw [h] <;> exact ⟨rfl, by nlinarith⟩
  refine ⟨he, ?_⟩
  rw [he, ncard_pair]
  intro e
  have := congrArg Complex.im e
  simp only at this
  linarith

/-- The left round circle meets the right one in two points, both over zero. -/
theorem commonPair_spec {z : ℂ} :
    ((z.re + 1 / 2) ^ 2 + z.im ^ 2 = 1 ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1) ↔
      z.re = 0 ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1 :=
  ⟨fun ⟨h, h'⟩ => ⟨by linarith, h'⟩, fun ⟨h, h'⟩ => ⟨by nlinarith, h'⟩⟩

variable {C : Finset ℝ} {a b : ℝ}

/-- The bounds of a gap. -/
theorem IsTipGap.bounds (g : IsTipGap C a b) (hC : ∀ c ∈ C, 9 / 10 < c ∧ c < 3 / 2) :
    (a = -1 ∨ 9 / 10 < a ∧ a < 3 / 2 ∧ a ∈ C) ∧ (b = 2 ∨ 9 / 10 < b ∧ b < 3 / 2 ∧ b ∈ C) :=
  ⟨g.left.imp_right fun h => ⟨(hC a h).1, (hC a h).2, h⟩,
    g.right.imp_right fun h => ⟨(hC b h).1, (hC b h).2, h⟩⟩

/-- Every abscissa in the tip off the verticals lies in a gap. -/
theorem exists_tipGap {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 2) (hxC : x ∉ C) :
    ∃ a b, IsTipGap C a b ∧ x ∈ Ioo a b := by
  classical
  set A := insert (-1 : ℝ) (C.filter (· < x))
  set B := insert (2 : ℝ) (C.filter (x < ·))
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  have hB : B.Nonempty := Finset.insert_nonempty _ _
  have ha : A.max' hA < x := (A.max'_lt_iff hA).2 fun c hc => by
    rcases Finset.mem_insert.1 hc with rfl | h
    exacts [hx.1, (Finset.mem_filter.1 h).2]
  have hb : x < B.min' hB := (B.lt_min'_iff hB).2 fun c hc => by
    rcases Finset.mem_insert.1 hc with rfl | h
    exacts [hx.2, (Finset.mem_filter.1 h).2]
  refine ⟨_, _, ⟨(Finset.mem_insert.1 (A.max'_mem hA)).imp_right fun h => (Finset.mem_filter.1 h).1,
    (Finset.mem_insert.1 (B.min'_mem hB)).imp_right fun h => (Finset.mem_filter.1 h).1,
    ha.trans hb, fun c hc hI => ?_⟩, ha, hb⟩
  rcases lt_or_gt_of_ne (fun e => hxC (e ▸ hc) : c ≠ x) with h | h
  · exact (A.le_max' c (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, h⟩))).not_gt hI.1
  · exact (B.min'_le c (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, h⟩))).not_gt hI.2

/-- A slab of the tip is the inside of a closed disc. -/
theorem exists_tipSlab_disc (ha : a = -1 ∨ 9 / 10 < a ∧ a < 3 / 2) (hab : a < b)
    (hb : 9 / 10 < b) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = tipSlab a b ∧
      E '' closedBall 0 1 = {z : ℂ | (z.re - 1 / 2) ^ 2 + z.im ^ 2 ≤ 1 ∧
        1 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2 ∧ z.re ∈ Icc a b} := by
  rcases ha with rfl | ⟨ha1, ha2⟩
  · set s : ℝ → ℝ := fun v => √(1 - v ^ 2) with hs
    set l : ℝ → ℝ := fun v => max (1 / 2 - s v) (-(1 / 2) + s v) with hl
    set r : ℝ → ℝ := fun v => min (1 / 2 + s v) b with hr
    have hs1 : ∀ v, s v ≤ 1 := fun v => Real.sqrt_le_one.2 (by nlinarith)
    have hs0 : ∀ v, 0 ≤ s v := fun v => Real.sqrt_nonneg _
    have hlt : ∀ v ∈ Ioo (-1 : ℝ) 1, l v < r v := fun v hv => by
      have : 0 < s v := Real.sqrt_pos.2 (by nlinarith [hv.1, hv.2])
      simp only [hl, hr, max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith [hs1 v]⟩
    have he : l (-1) = r (-1) ∧ l 1 = r 1 := by
      have : min (1 / 2 : ℝ) b = 1 / 2 := min_eq_left (by linarith)
      norm_num [hl, hr, hs, this]
    obtain ⟨hi, hcl, hop, -⟩ := graphMap_spec (k := 1) one_pos hlt he
    refine ⟨_, continuousOn_graphMap (by fun_prop) (by fun_prop) he, hi, ?_, ?_⟩
    · rw [hop]
      ext z
      simp only [tipSlab, mem_ofPred_eq, mem_fingerTip_iff, div_one, hl, hr, max_lt_iff, lt_min_iff]
      constructor
      · rintro ⟨hv, ⟨h1, h1'⟩, h2, h3⟩
        have hss : s z.im ^ 2 = 1 - z.im ^ 2 := Real.sq_sqrt (by nlinarith [hv.1, hv.2])
        refine ⟨⟨by nlinarith, by nlinarith [hs0 z.im]⟩, by linarith [hs0 z.im], h3⟩
      · rintro ⟨⟨h1, h2⟩, -, h3⟩
        have hv : z.im ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
        have hss : s z.im ^ 2 = 1 - z.im ^ 2 := Real.sq_sqrt (by nlinarith [hv.1, hv.2])
        obtain ⟨h4, h5⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq
          (show (z.re - 1 / 2) ^ 2 < s z.im ^ 2 by linarith) (hs0 _))
        exact ⟨hv, ⟨by linarith, by nlinarith [hs0 z.im]⟩, by linarith, h3⟩
    · rw [hcl]
      ext z
      simp only [mem_ofPred_eq, div_one, hl, hr, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨hv, ⟨h1, h1'⟩, h2, h3⟩
        have hss : s z.im ^ 2 = 1 - z.im ^ 2 := Real.sq_sqrt (by nlinarith [hv.1, hv.2])
        exact ⟨by nlinarith, by nlinarith [hs0 z.im], by linarith [hs0 z.im], h3⟩
      · rintro ⟨h1, h2, -, h3⟩
        have hv : z.im ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
        have hss : s z.im ^ 2 = 1 - z.im ^ 2 := Real.sq_sqrt (by nlinarith [hv.1, hv.2])
        exact ⟨hv, ⟨by nlinarith [hs0 z.im], by nlinarith [hs0 z.im]⟩,
          by nlinarith [hs0 z.im], h3⟩
  · set k := √(1 - (a - 1 / 2) ^ 2) with hk
    have hk0 : 0 < k := Real.sqrt_pos.2 (by nlinarith)
    have hk2 : k ^ 2 = 1 - (a - 1 / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
    set r : ℝ → ℝ := fun v => min (1 / 2 + √(1 - (k * v) ^ 2)) b with hr
    have hlt : ∀ v ∈ Ioo (-1 : ℝ) 1, a < r v := fun v hv => by
      refine lt_min ?_ hab
      have h2 : v ^ 2 < 1 := by nlinarith [hv.1, hv.2]
      have : a - 1 / 2 < √(1 - (k * v) ^ 2) := (Real.lt_sqrt (by linarith)).2 (by
        rw [mul_pow]; nlinarith [mul_lt_mul_of_pos_left h2 (pow_pos hk0 2)])
      linarith
    have hend : √(1 - k ^ 2) = a - 1 / 2 := by
      rw [hk2, sub_sub_cancel, Real.sqrt_sq (by linarith)]
    have he : a = r (-1) ∧ a = r 1 := by
      simp only [hr, mul_neg, mul_one, neg_sq, hend, add_sub_cancel, min_eq_left hab.le, and_self]
    obtain ⟨hi, hcl, hop, -⟩ := graphMap_spec (l := fun _ => a) hk0 hlt he
    have hky : ∀ y : ℝ, k * (y / k) = y := fun y => mul_div_cancel₀ y hk0.ne'
    refine ⟨_, continuousOn_graphMap continuous_const (by fun_prop) he, hi, ?_, ?_⟩
    · rw [hop]
      ext z
      simp only [tipSlab, mem_ofPred_eq, mem_fingerTip_iff, hr, hky, lt_min_iff, mem_Ioo,
        div_lt_one hk0, lt_div_iff₀ hk0, neg_one_mul]
      constructor
      · rintro ⟨⟨hv, hv'⟩, h1, h2, h3⟩
        have h5 : 0 ≤ 1 - z.im ^ 2 := by linarith [sq_lt_sq' hv hv', sq_nonneg (a - 1 / 2)]
        have h6 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - z.im ^ 2)])
          (show z.re - 1 / 2 < √(1 - z.im ^ 2) by linarith)
        rw [Real.sq_sqrt h5] at h6
        exact ⟨⟨by linarith, by nlinarith [sq_nonneg z.im]⟩, h1, h3⟩
      · rintro ⟨⟨h1, -⟩, h3, h4⟩
        have h5 : z.im ^ 2 < k ^ 2 := by
          linarith [sq_le_sq' (show -(z.re - 1 / 2) ≤ a - 1 / 2 by linarith)
            (show a - 1 / 2 ≤ z.re - 1 / 2 by linarith)]
        refine ⟨abs_lt.1 (abs_lt_of_sq_lt_sq h5 hk0.le), h3, ?_, h4⟩
        linarith [Real.lt_sqrt_of_sq_lt (show (z.re - 1 / 2) ^ 2 < 1 - z.im ^ 2 by linarith)]
    · rw [hcl]
      ext z
      simp only [mem_ofPred_eq, hr, hky, le_min_iff, mem_Icc, div_le_one hk0, le_div_iff₀ hk0,
        neg_one_mul]
      constructor
      · rintro ⟨⟨hv, hv'⟩, h1, h2, h3⟩
        have h5 : 0 ≤ 1 - z.im ^ 2 := by linarith [sq_le_sq' hv hv', sq_nonneg (a - 1 / 2)]
        have h6 := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - z.im ^ 2)])
          (show z.re - 1 / 2 ≤ √(1 - z.im ^ 2) by linarith)
        rw [Real.sq_sqrt h5] at h6
        exact ⟨by linarith, by nlinarith [sq_nonneg z.im], h1, h3⟩
      · rintro ⟨h1, -, h3, h4⟩
        have h5 : z.im ^ 2 ≤ k ^ 2 := by
          linarith [sq_le_sq' (show -(z.re - 1 / 2) ≤ a - 1 / 2 by linarith)
            (show a - 1 / 2 ≤ z.re - 1 / 2 by linarith)]
        refine ⟨abs_le.1 (abs_le_of_sq_le_sq h5 hk0.le), h3, ?_, h4⟩
        linarith [Real.le_sqrt_of_sq_le (show (z.re - 1 / 2) ^ 2 ≤ 1 - z.im ^ 2 by linarith)]

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {j : Fin D.k}

/-- In the disc of radius two the lower circles of a sided finger are the left round circle and
the verticals, the upper circle the right round circle. -/
theorem IsSidedFinger.mem_circles_iff (h : IsSidedFinger D R φ C j) {u : ℂ}
    (hu : u ∈ closedBall (0 : ℂ) 2) :
    (φ u ∈ circleSet h.isStraightFinger.isFingerDisc.stabilised.lower ↔
        (u.re + 1 / 2) ^ 2 + u.im ^ 2 = 1 ∨ u.re ∈ C) ∧
      (φ u ∈ circleSet h.isStraightFinger.isFingerDisc.stabilised.upper ↔
        (u.re - 1 / 2) ^ 2 + u.im ^ 2 = 1) := by
  refine ⟨?_, ?_⟩
  · rw [h.isStraightFinger.isFingerDisc.mem_lower_iff hu, mem_spheres_iff.1]
    exact or_congr_right (h.mem_lower u (fingerBox_subset (closedBall_subset_fingerBox hu)))
  · rw [h.isStraightFinger.isFingerDisc.mem_upper_iff hu, mem_spheres_iff.2]

/-- **A slab of the tip is a region, a square or, at the end, a bigon.** -/
theorem IsSidedFinger.isPolygonRegion_tipSlab (h : IsSidedFinger D R φ C j)
    (g : IsTipGap C a b) :
    (∀ z ∈ tipSlab a b, connectedComponentIn
        (univ \ (circleSet h.isStraightFinger.isFingerDisc.stabilised.lower ∪
          circleSet h.isStraightFinger.isFingerDisc.stabilised.upper)) (φ z) = φ '' tipSlab a b) ∧
      IsPolygonRegion univ (circleSet h.isStraightFinger.isFingerDisc.stabilised.lower)
        (circleSet h.isStraightFinger.isFingerDisc.stabilised.upper) (if b = 2 then 2 else 4)
        (φ '' tipSlab a b) := by
  have hd := h.isStraightFinger.isFingerDisc
  obtain ⟨ha, hb⟩ := g.bounds fun c hc => ⟨h.lt c hc, h.lt_three_halves c hc⟩
  have hb' : 9 / 10 < b := by
    rcases hb with rfl | hb
    exacts [by norm_num, hb.1]
  obtain ⟨E, hEc, hEi, hop, hcl⟩ :=
    exists_tipSlab_disc (ha.imp_right fun h => ⟨h.1, h.2.1⟩) g.lt hb'
  set S := tipSlab a b
  set K := E '' closedBall (0 : ℂ) 1
  have hK : ∀ z ∈ K, z ∈ closedBall (0 : ℂ) 2 := fun z hz => by
    obtain ⟨h1, -, -⟩ := hcl.le hz
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith
  have hS : IsOpen S := pieces_open.2.1.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hSK : S ⊆ K := hop ▸ image_mono ball_subset_closedBall
  have hoff : ∀ z ∈ S, φ z ∉ circleSet h.isStraightFinger.isFingerDisc.stabilised.lower ∪
      circleSet h.isStraightFinger.isFingerDisc.stabilised.upper := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_fingerTip_iff.1 hz.1
    rw [mem_union, (h.mem_circles_iff (hK z (hSK hz))).1, (h.mem_circles_iff (hK z (hSK hz))).2]
    rintro ((e | e) | e)
    exacts [h2.ne' e, g.notMem _ e hz.2, h1.ne e]
  have hbd : ∀ z ∈ K, z ∉ S → φ z ∈ circleSet h.isStraightFinger.isFingerDisc.stabilised.lower ∪
      circleSet h.isStraightFinger.isFingerDisc.stabilised.upper := fun z hz hzS => by
    obtain ⟨h1, h2, h3, h4⟩ := hcl.le hz
    rw [mem_union, (h.mem_circles_iff (hK z hz)).1, (h.mem_circles_iff (hK z hz)).2]
    by_contra hn
    simp only [not_or] at hn
    obtain ⟨⟨n1, n2⟩, n3⟩ := hn
    refine hzS ⟨mem_fingerTip_iff.2 ⟨h1.lt_of_ne n3, h2.lt_of_ne' n1⟩, ?_, ?_⟩
    · rcases ha with rfl | ha
      · nlinarith
      · exact h3.lt_of_ne fun e => n2 (e ▸ ha.2.2)
    · rcases hb with rfl | hb
      · nlinarith
      · exact h4.lt_of_ne fun e => n2 (e.symm ▸ hb.2.2)
  refine ⟨fun z hz => connectedComponentIn_plane (D := hd.stabilised) hd.isDisc hEc hop hS
    (fun z hz => hd.subset (hK z hz)) hoff hbd hz, ?_⟩
  -- the corners
  set a' : ℝ := if a = -1 then 0 else a
  set P : Set ℂ := {z | (z.re = a' ∨ z.re = b ∧ b ≠ 2) ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1}
  have ha' : a' = 0 ∧ a = -1 ∨ a' = a ∧ 9 / 10 < a ∧ a < 3 / 2 ∧ a ∈ C := by
    rcases ha with rfl | ha
    · exact Or.inl ⟨if_pos rfl, rfl⟩
    · exact Or.inr ⟨if_neg (by linarith [ha.1]), ha⟩
  have hab' : a' < b := by rcases ha' with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith [g.lt]
  have hPK : P ⊆ K := by
    rintro z ⟨hz, h1⟩
    refine hcl.ge ⟨h1.le, ?_, ?_⟩
    · rcases hz with hz | ⟨hz, -⟩ <;> rcases ha' with ⟨e, -⟩ | ⟨e, h'⟩ <;>
        nlinarith [g.lt]
    · rcases hz with hz | ⟨hz, -⟩ <;> rcases ha' with ⟨e, e'⟩ | ⟨e, -⟩ <;>
        exact ⟨by linarith [g.lt], by linarith [g.lt]⟩
  have hP : ∀ z ∈ K, φ z ∈ circleSet h.isStraightFinger.isFingerDisc.stabilised.lower ∩
      circleSet h.isStraightFinger.isFingerDisc.stabilised.upper ↔ z ∈ P := fun z hz => by
    obtain ⟨h1, h2, h3, h4⟩ := hcl.le hz
    rw [mem_inter_iff, (h.mem_circles_iff (hK z hz)).1, (h.mem_circles_iff (hK z hz)).2]
    refine and_congr_left fun hu => ⟨fun hl => ?_, ?_⟩
    · rcases hl with hl | hl
      · have h0 := (commonPair_spec.1 ⟨hl, hu⟩).1
        rcases ha' with ⟨e, -⟩ | ⟨-, h', -⟩
        · exact Or.inl (h0.trans e.symm)
        · linarith
      · have hne : z.re = a ∨ z.re = b := by
          by_contra hne
          rw [not_or] at hne
          exact g.notMem _ hl ⟨h3.lt_of_ne' hne.1, h4.lt_of_ne hne.2⟩
        rcases hne with e | e
        · rcases ha' with ⟨-, e'⟩ | ⟨e', -⟩
          · linarith [h.lt _ hl]
          · exact Or.inl (e.trans e'.symm)
        · exact Or.inr ⟨e, by linarith [h.lt_three_halves _ hl]⟩
    · rintro (e | ⟨e, hb2⟩)
      · rcases ha' with ⟨e', -⟩ | ⟨e', -, -, haC⟩
        · exact Or.inl (commonPair_spec.2 ⟨e.trans e', hu⟩).1
        · exact Or.inr (by rw [e, e']; exact haC)
      · exact Or.inr (e.symm ▸ (hb.resolve_left hb2).2.2)
  have hcount : P.ncard = if b = 2 then 2 else 4 := by
    have h01 : (a' - 1 / 2) ^ 2 < 1 := by
      rcases ha' with ⟨e, -⟩ | ⟨e, h1, h2, -⟩ <;> rw [e] <;> nlinarith
    obtain ⟨hpa, hca⟩ := verticalPair_spec h01
    split_ifs with e
    · rw [← hca]
      congr 1
      ext z
      simp [P, e]
    · obtain ⟨hb1, hb2, -⟩ := hb.resolve_left e
      obtain ⟨hpb, hcb⟩ := verticalPair_spec (c := b) (by nlinarith)
      have hsplit : P = {z : ℂ | z.re = a' ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1} ∪
          {z : ℂ | z.re = b ∧ (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1} := by
        ext z
        simp [P, e, or_and_right]
      rw [hsplit, ncard_union_eq (disjoint_left.2 fun z h1 h2 => hab'.ne (h1.1.symm.trans h2.1))
        (hpa ▸ toFinite _) (hpb ▸ toFinite _), hca, hcb]
  have hPf : P.Finite := finite_of_ncard_ne_zero (by rw [hcount]; split_ifs <;> decide)
  rw [← hcount]
  refine isPolygonRegion_plane (D := hd.stabilised) hd.isDisc hEc hop hS
    (fun z hz => hd.subset (hK z hz)) hoff hbd hEi
    hPf hPK hP fun v hv => ?_
  obtain ⟨hvre, hvu⟩ := hv
  have hv2 : ‖v‖ < 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm, Complex.normSq_apply]
    rcases hvre with e | ⟨e, hb2⟩
    · rcases ha' with ⟨e', -⟩ | ⟨e', -, h2, -⟩ <;> nlinarith
    · nlinarith [(hb.resolve_left hb2).2.1]
  have him : v.im ≠ 0 := by
    intro h0
    rw [h0] at hvu
    rcases hvre with e | ⟨e, hb2⟩
    · rcases ha' with ⟨e', -⟩ | ⟨e', h1, h2, -⟩ <;> nlinarith
    · nlinarith [(hb.resolve_left hb2).1, (hb.resolve_left hb2).2.1]
  set sb : ℂ → ℝ := fun u => 1 - ((u.re - 1 / 2) ^ 2 + u.im ^ 2)
  have hsb : ∀ d (t : ℝ), sb (v + t • d) =
      t * (-(2 * (v.re - 1 / 2) * d.re + 2 * v.im * d.im)) +
        t ^ 2 * (-(d.re ^ 2 + d.im ^ 2)) := fun d t => by
    simp only [sb, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination -hvu
  have side : ∀ c ∈ C, v.re = c → ∀ (σ : ℝ) (I : Set ℝ), (σ = 1 ∨ σ = -1) → IsOpen I → c ∈ I →
      I ⊆ Ioi (1 / 2) → (∀ x ∈ I, x ∈ Ioo a b ↔ 0 < σ * (x - c)) →
      ∃ (N : Set ℂ) (sa sb : ℂ → ℝ), IsOpen N ∧ v ∈ N ∧ N ⊆ fingerBox ∧
        ContinuousOn sa N ∧ ContinuousOn sb N ∧
        (∀ u ∈ N, (φ u ∈ circleSet h.isStraightFinger.isFingerDisc.stabilised.lower ↔ sa u = 0) ∧
          (φ u ∈ circleSet h.isStraightFinger.isFingerDisc.stabilised.upper ↔ sb u = 0)) ∧
        (∀ j : ZMod 4, ∃ᶠ u in 𝓝 v, 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb u ∧
          0 < (-1 : ℝ) ^ (j.val / 2) * sa u) ∧
        ∀ u ∈ N, u ∈ S ↔ 0 < sb u ∧ 0 < sa u := by
    intro c hc hvc σ I hσ hI hcI hIhalf hIS
    refine ⟨ball 0 2 ∩ Complex.re ⁻¹' (I \ ↑(C.erase c)), fun u => σ * (u.re - c), sb,
      isOpen_ball.inter ((hI.sdiff (C.erase c).finite_toSet.isClosed).preimage
        Complex.continuous_re), ⟨mem_ball_zero_iff.2 hv2, ?_⟩,
      inter_subset_left.trans (ball_subset_closedBall.trans closedBall_subset_fingerBox),
      by fun_prop, by fun_prop, fun u hu => ?_, ?_, fun u hu => ?_⟩
    · rw [mem_preimage, hvc]
      exact ⟨hcI, by simp⟩
    · have hhalf : 1 / 2 < u.re := hIhalf hu.2.1
      rw [(h.mem_circles_iff (ball_subset_closedBall hu.1)).1,
        (h.mem_circles_iff (ball_subset_closedBall hu.1)).2]
      refine ⟨⟨fun hl => ?_, fun hl => Or.inr ?_⟩, by simp only [sb]; constructor <;> intro <;>
        linarith⟩
      · rcases hl with hl | hl
        · nlinarith
        · show σ * (u.re - c) = 0
          rw [show u.re = c from by_contra fun hne =>
            hu.2.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hl⟩)), sub_self, mul_zero]
      · rcases hσ with rfl | rfl <;> rwa [show u.re = c by linarith]
    · refine fun j => frequently_signs (La := fun d => σ * d.re) (Qa := fun _ => 0)
        (fun d t => ?_) hsb (fun x y => ?_) j
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hvc]
        ring
      · refine ⟨⟨σ * x, (-y - 2 * (v.re - 1 / 2) * (σ * x)) / (2 * v.im)⟩, ?_, ?_⟩
        · rcases hσ with rfl | rfl <;> ring
        · field_simp
          ring
    · have hhalf : 1 / 2 < u.re := hIhalf hu.2.1
      simp only [S, tipSlab, mem_ofPred_eq, mem_fingerTip_iff, sb, sub_pos, hIS _ hu.2.1]
      exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, by nlinarith⟩, hh.2⟩⟩
  rcases hvre with hvre | ⟨hvre, hb2⟩
  · rcases ha' with ⟨e, rfl⟩ | ⟨e, ha1, -, haC⟩
    · -- a common point
      have hv0 : v.re = 0 := hvre.trans e
      refine ⟨ball 0 2 ∩ Complex.re ⁻¹' Ioo (-(1 / 2)) (1 / 2),
        fun u => (u.re + 1 / 2) ^ 2 + u.im ^ 2 - 1, sb,
        isOpen_ball.inter (isOpen_Ioo.preimage Complex.continuous_re),
        ⟨mem_ball_zero_iff.2 hv2, by norm_num [hv0]⟩,
        inter_subset_left.trans (ball_subset_closedBall.trans closedBall_subset_fingerBox),
        by fun_prop, by fun_prop, fun u hu => ?_, ?_, fun u hu => ?_⟩
      · rw [(h.mem_circles_iff (ball_subset_closedBall hu.1)).1,
          (h.mem_circles_iff (ball_subset_closedBall hu.1)).2, sub_eq_zero]
        exact ⟨or_iff_left fun hl => by linarith [h.lt _ hl, hu.2.2],
          by simp only [sb]; constructor <;> intro <;> linarith⟩
      · refine fun j => frequently_signs (La := fun d => d.re + 2 * v.im * d.im)
          (Qa := fun d => d.re ^ 2 + d.im ^ 2) (fun d t => ?_) hsb (fun x y => ?_) j
        · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
            smul_eq_mul, hv0]
          rw [hv0] at hvu
          linear_combination hvu
        · refine ⟨⟨(x + y) / 2, (x - y) / (4 * v.im)⟩, ?_, ?_⟩ <;>
            simp only [hv0] <;> field_simp <;> ring
      · simp only [S, tipSlab, mem_ofPred_eq, mem_fingerTip_iff, sb, sub_pos]
        exact ⟨fun hh => hh.1, fun hh => ⟨hh, by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
    · refine side a haC (hvre.trans e) 1 (Ioo (1 / 2) b) (Or.inl rfl) isOpen_Ioo
        ⟨by linarith, g.lt⟩ (fun x hx => hx.1) fun x hx => ?_
      simp only [mem_Ioo, one_mul, sub_pos]
      exact ⟨fun hh => hh.1, fun hh => ⟨hh, hx.2⟩⟩
  · obtain ⟨hb1, -, hbC⟩ := hb.resolve_left hb2
    refine side b hbC hvre (-1) (Ioo (max a (1 / 2)) 2) (Or.inr rfl) isOpen_Ioo
      ⟨max_lt g.lt (by linarith), by linarith [h.lt_three_halves b hbC]⟩
      (fun x hx => lt_of_le_of_lt (le_max_right _ _) hx.1) fun x hx => ?_
    simp only [mem_Ioo, neg_one_mul, neg_sub, sub_pos]
    exact ⟨fun hh => hh.2, fun hh => ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hh⟩⟩

/-- A point of the tip off the circles lies in a slab. -/
theorem IsSidedFinger.exists_tipSlab (h : IsSidedFinger D R φ C j) {z : ℂ} (hz : z ∈ fingerTip)
    (hoff : φ z ∉ circleSet h.isStraightFinger.isFingerDisc.stabilised.lower) :
    ∃ a b, IsTipGap C a b ∧ z ∈ tipSlab a b := by
  obtain ⟨h1, h2⟩ := mem_fingerTip_iff.1 hz
  obtain ⟨a, b, g, hab⟩ := exists_tipGap (C := C) (x := z.re) ⟨by nlinarith, by nlinarith⟩
    fun hc => hoff ((h.mem_circles_iff (pieces_subset.2.1 hz)).1.2 (Or.inr hc))
  exact ⟨a, b, g, hz, hab⟩

/-- **The regions in the tip** are squares and bigons. -/
theorem IsSidedFinger.isPolygonRegion_of_mem_fingerTip (h : IsSidedFinger D R φ C j) {z : ℂ}
    (hz : z ∈ fingerTip)
    (hoff : φ z ∉ circleSet h.isStraightFinger.isFingerDisc.stabilised.lower) :
    ∃ n, (n = 2 ∨ n = 4) ∧
      IsPolygonRegion univ (circleSet h.isStraightFinger.isFingerDisc.stabilised.lower)
        (circleSet h.isStraightFinger.isFingerDisc.stabilised.upper) n
        (connectedComponentIn
          (univ \ (circleSet h.isStraightFinger.isFingerDisc.stabilised.lower ∪
            circleSet h.isStraightFinger.isFingerDisc.stabilised.upper)) (φ z)) := by
  obtain ⟨a, b, g, hzs⟩ := h.exists_tipSlab hz hoff
  obtain ⟨hc, hp⟩ := h.isPolygonRegion_tipSlab g
  rw [hc z hzs]
  exact ⟨_, by split_ifs <;> simp, hp⟩

/-- **The tip has Euler measure one half.** -/
theorem IsSidedFinger.eulerMeasure_fingerTip (h : IsSidedFinger D R φ C j) :
    eulerMeasure (range ∘ h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (range ∘ h.isStraightFinger.isFingerDisc.pairData.addPair.upper)
      ((φ '' fingerTip).indicator 1) = 1 / 2 := by
  classical
  set A := insert (-1 : ℝ) C
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  have hlast : ∀ {a : ℝ}, IsTipGap C a 2 → a = A.max' hA := fun {a} g => by
    refine le_antisymm (A.le_max' a (Finset.mem_insert.2 g.left)) (not_lt.1 fun hlt => ?_)
    rcases Finset.mem_insert.1 (A.max'_mem hA) with e | e
    · rcases g.left with h' | h'
      · linarith
      · linarith [h.lt _ h']
    · exact g.notMem _ e ⟨hlt, by linarith [h.lt_three_halves _ e]⟩
  have g₀ : IsTipGap C (A.max' hA) 2 := by
    refine ⟨Finset.mem_insert.1 (A.max'_mem hA), Or.inl rfl, (A.max'_lt_iff hA).2 fun c hc => ?_,
      fun c hc hI => (A.le_max' c (Finset.mem_insert_of_mem hc)).not_gt hI.1⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    exacts [by norm_num, by linarith [h.lt_three_halves _ hc]]
  have hsub : ∀ a b, φ '' tipSlab a b ⊆ φ '' fingerTip := fun a b =>
    image_mono fun z hz => hz.1
  refine eulerMeasure_indicator_squares_bigon
    (B := φ '' tipSlab (A.max' hA) 2)
    (T := (((A ×ˢ C).filter fun p => IsTipGap C p.1 p.2)).image fun p => φ '' tipSlab p.1 p.2)
    (by simpa using (h.isPolygonRegion_tipSlab g₀).2) (fun T hT => ?_) fun q hq => ⟨?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨hp, g⟩ := Finset.mem_filter.1 hp
    have hp2 : p.2 ≠ 2 := by linarith [h.lt_three_halves _ (Finset.mem_product.1 hp).2]
    simpa [hp2] using (h.isPolygonRegion_tipSlab g).2
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, b, g, hzs⟩ := h.exists_tipSlab hz fun hl => hq (Or.inl hl)
    rcases g.right with rfl | hb
    · exact Or.inl (hlast g ▸ mem_image_of_mem φ hzs)
    · exact Or.inr ⟨_, Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_insert.2 g.left, hb⟩, g⟩, rfl⟩, mem_image_of_mem φ hzs⟩
  · rintro (hq' | ⟨T, hT, hq'⟩)
    · exact hsub _ _ hq'
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hT
      exact hsub _ _ hq'

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
