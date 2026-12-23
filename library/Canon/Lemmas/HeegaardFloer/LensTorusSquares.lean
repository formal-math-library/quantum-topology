/-
The squares and crossings of the genus one diagram of the lens space `L(p, q)`.
-/
import Canon.Lemmas.HeegaardFloer.LensTorus

/-!
# The cell code of the standard diagram of `L(p, q)`

For coprime `p` and `q` the standard diagram of genus one of `L(p, q)` cuts the torus into `p`
squares, and the code read off it is `lensEdge p α` with `α q ≡ -1` modulo `p`.

## Main result

* `HeegaardFloer.exists_isHatHomology_lensSpace`: `L(p, q)` has a hat Heegaard Floer homology of
  dimension `p`.
-/

open Set Complex Topology
open scoped Real

noncomputable section

namespace HeegaardFloer

namespace LensTorus

open Manifold3

variable {p : ℕ} [NeZero p] {q : ℤ}

/-- The unit square `(r, r + 1) × (0, 1)` of the angle plane. -/
def square (r : ℤ) : Set ℂ := Ioo (r : ℝ) (r + 1) ×ℂ Ioo 0 1

/-- The region of the residue `ρ`: the image of a unit square numbered `ρ` modulo `p`. -/
def squareImage (q : ℤ) (ρ : ZMod p) : Set (LensSpace p q) := point p q '' square ρ.val

/-- A square lies in the region of its number modulo `p`. -/
theorem point_mem_squareImage {r : ℤ} {ρ : ZMod p} (hr : (r : ZMod p) = ρ) {z : ℂ}
    (hz : z ∈ square r) : point p q z ∈ squareImage q ρ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  refine ⟨⟨z.re + ((ρ.val : ℤ) - r : ℤ), z.im⟩, ⟨⟨?_, ?_⟩, h3⟩, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · refine point_eq_iff.2 ⟨(ρ.val : ℤ) - r, 0, ?_, rfl, by simp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hr, sub_self, mul_zero, sub_zero]

/-- Different regions are disjoint. -/
theorem squareImage_unique (hq : IsCoprime (p : ℤ) q) {ρ σ : ZMod p} {y : LensSpace p q}
    (h : y ∈ squareImage q ρ)
    (h' : y ∈ squareImage q σ) : ρ = σ := by
  obtain ⟨z, ⟨⟨a1, a2⟩, a3, a4⟩, rfl⟩ := h
  obtain ⟨z', ⟨⟨b1, b2⟩, b3, b4⟩, he⟩ := h'
  obtain ⟨k, l, hkl, hk, hl⟩ := point_eq_iff.1 he
  obtain rfl := int_eq_zero_of_lt (x := z'.im - z.im) (k := l) (by linarith) (by linarith)
    (by linarith)
  have hk' : (k : ℝ) = ((σ.val : ℤ) : ℝ) - (ρ.val : ℤ) := by
    have h1 : -1 < (k : ℝ) - (((σ.val : ℤ) : ℝ) - (ρ.val : ℤ)) := by linarith
    have h2 : (k : ℝ) - (((σ.val : ℤ) : ℝ) - (ρ.val : ℤ)) < 1 := by linarith
    have := int_eq_zero_of_lt (k := k - ((σ.val : ℤ) - (ρ.val : ℤ))) (by push_cast; ring) h1 h2
    have e : k = (σ.val : ℤ) - (ρ.val : ℤ) := by omega
    rw [e]; push_cast; ring
  have hk'' : k = (σ.val : ℤ) - (ρ.val : ℤ) := by exact_mod_cast hk'
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (hq.dvd_of_dvd_mul_left (show (p : ℤ) ∣ q * k by simpa using hkl))
  rw [hk''] at this
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at this
  exact this.symm

/-- A point off the circles lies in one of the squares. -/
theorem exists_mem_squareImage (hq : IsCoprime (p : ℤ) q) {z : ℂ}
    (hz : point p q z ∉ range (Function.uncurry (lower p q)) ∪ range (Function.uncurry (upper p q)))
      :
    ∃ ρ, point p q z ∈ squareImage q ρ := by
  rw [mem_union, not_or, point_mem_range_lower hq, point_mem_range_upper] at hz
  have hm : ∀ x : ℝ, (¬∃ m : ℤ, x = m) → (⌊x⌋ : ℝ) < x := fun x h =>
    lt_of_le_of_ne (Int.floor_le x) fun e => h ⟨_, e.symm⟩
  have hy := hm _ hz.1
  have hx := hm _ hz.2
  have hy' := Int.lt_floor_add_one z.im
  have hx' := Int.lt_floor_add_one z.re
  obtain ⟨k, hk⟩ := exists_dvd_sub_mul hq (-⌊z.im⌋)
  have he : point p q ⟨z.re + k, z.im - ⌊z.im⌋⟩ = point p q z :=
    point_eq_iff.2 ⟨k, -⌊z.im⌋, hk, rfl, by push_cast; ring⟩
  refine ⟨((⌊z.re⌋ + k : ℤ) : ZMod p), he ▸ point_mem_squareImage rfl ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith
  · linarith
  · linarith

/-- A square lies off the two circles. -/
theorem point_notMem_of_mem_square (hq : IsCoprime (p : ℤ) q) {r : ℤ} {z : ℂ} (hz : z ∈ square r) :
    point p q z ∉ range (Function.uncurry (lower p q)) ∪ range (Function.uncurry (upper p q)) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rintro (h | h)
  · obtain ⟨l, hl⟩ := (point_mem_range_lower hq).1 h
    obtain rfl := int_eq_zero_of_lt hl (by linarith) h4
    simp [hl] at h3
  · obtain ⟨l, hl⟩ := point_mem_range_upper.1 h
    have := int_eq_zero_of_lt (x := z.re - r) (k := l - r) (by push_cast; linarith) (by linarith)
      (by linarith)
    obtain rfl : l = r := by omega
    linarith

/-- A square is convex. -/
theorem convex_square (r : ℤ) : Convex ℝ (square r) := by
  have h : square r = ({z : ℂ | (r : ℝ) < z.re} ∩ {z : ℂ | z.re < r + 1}) ∩
      ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < 1}) := by
    ext z
    simp only [square, mem_reProdIm, mem_Ioo, mem_inter_iff, mem_ofPred_eq]
  rw [h]
  exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt _))

/-- The angle coordinates are injective on a square. -/
theorem injOn_point_square (r : ℤ) : InjOn (point p q) (square r) := by
  intro z hz w hw h
  refine (eq_of_point_eq h.symm ?_ ?_).symm
  · exact abs_lt.2 ⟨by linarith [hz.1.2, hw.1.1], by linarith [hz.1.1, hw.1.2]⟩
  · exact abs_lt.2 ⟨by linarith [hz.2.2, hw.2.1], by linarith [hz.2.1, hw.2.2]⟩

/-- The squares are the regions of the diagram. -/
theorem region_eq [T2Space (LensSpace p q)] (hq : IsCoprime (p : ℤ) q) {ρ : ZMod p}
    {y : LensSpace p q}
    (hy : y ∈ squareImage q ρ) :
    region (lowerPiece p q ∩ upperPiece p q)
      (range (Function.uncurry (lower p q)) ∪ range (Function.uncurry (upper p q))) y =
      squareImage q ρ := by
  have hQ : IsOpen (square (ρ.val : ℤ)) := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 (isOpenMap_point (p := p) (q := q) _ hQ)
  have hUT : U ∩ (lowerPiece p q ∩ upperPiece p q) = point p q '' square (ρ.val : ℤ) := by
    ext v
    constructor
    · rintro ⟨hvU, hvT⟩
      have h2 : (⟨v, hvT⟩ : ↥(lowerPiece p q ∩ upperPiece p q)) ∈ Subtype.val ⁻¹' U := hvU
      rw [hU'] at h2
      obtain ⟨z, hz, hz'⟩ := h2
      exact ⟨z, hz, congrArg Subtype.val hz'⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, point_mem z⟩
      have h2 : (⟨point p q z, point_mem z⟩ : ↥(lowerPiece p q ∩ upperPiece p q)) ∈
          Subtype.val ⁻¹' U := by
        rw [hU']
        exact ⟨z, hz, rfl⟩
      exact h2
  refine connectedComponentIn_eq_image_of_isOpen continuous_point hU hUT point_mem
    (convex_square _).isPreconnected
    (K := Icc ((ρ.val : ℤ) : ℝ) ((ρ.val : ℤ) + 1) ×ℂ Icc 0 1)
    (isCompact_Icc.reProdIm isCompact_Icc)
    (fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
    (fun z hz => point_notMem_of_mem_square hq hz) (fun z hz hz' => ?_) hy
  by_contra hC
  rw [mem_union, not_or, point_mem_range_lower hq, point_mem_range_upper] at hC
  refine hz' ⟨⟨lt_of_le_of_ne hz.1.1 fun h => hC.2 ⟨_, h.symm⟩,
    lt_of_le_of_ne hz.1.2 fun h => hC.2 ⟨(ρ.val : ℤ) + 1, ?_⟩⟩,
    lt_of_le_of_ne hz.2.1 fun h => hC.1 ⟨0, by simp [← h]⟩,
    lt_of_le_of_ne hz.2.2 fun h => hC.1 ⟨1, by simp [h]⟩⟩
  rw [h]; push_cast; ring

/-- A square is an open disc in the torus. -/
theorem nonempty_homeomorph_squareImage [T2Space (LensSpace p q)] (ρ : ZMod p) :
    Nonempty (↥(squareImage q ρ) ≃ₜ ↥(Metric.ball (0 : ℂ) 1)) := by
  have hQo : IsOpen (square (ρ.val : ℤ)) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hemb : IsEmbedding fun z : ↥(square (ρ.val : ℤ)) => point p q (z : ℂ) :=
    IsEmbedding.subtypeVal.comp
      (isOpenEmbedding_point (p := p) (q := q) hQo (injOn_point_square _)).isEmbedding
  have hrange : range (fun z : ↥(square (ρ.val : ℤ)) => point p q (z : ℂ)) = squareImage q ρ := by
    ext q
    exact ⟨fun ⟨z, h⟩ => ⟨z, z.2, h⟩, fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩⟩
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_square (ρ.val : ℤ))
    (by
      rw [hQo.interior_eq]
      exact ⟨⟨(ρ.val : ℤ) + 1 / 2, 1 / 2⟩, ⟨by simp, by norm_num⟩, by norm_num, by norm_num⟩)
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _))
  rw [hQo.interior_eq] at he
  exact ⟨((Homeomorph.setCongr hrange).symm.trans hemb.toHomeomorph.symm).trans
    ((e.image _).trans (Homeomorph.setCongr he))⟩

/-- The crossing `k`: the point with the angles `(k, 0)`. -/
def center (k : Fin p) : ℂ := ((k.val : ℝ) : ℂ)

omit [NeZero p] in
/-- The first angle of the crossing `k` is `k`. -/
theorem center_re (k : Fin p) : (center k).re = k.val := ofReal_re _

omit [NeZero p] in
/-- The second angle of a crossing is zero. -/
theorem center_im (k : Fin p) : (center k).im = 0 := ofReal_im _

/-- A unit step in the direction `i ^ j` from a crossing leads to the crossing at the other end of
the arc. -/
theorem point_center_add_I_pow {α : Fin p} (hα : crossingIndex α * (q : ZMod p) = -1)
    (d : Fin p × ZMod 4) (w : ℂ) :
    point p q (center d.1 + I ^ d.2.val + w) =
      point p q (center (lensEdge p α d).1 + w) := by
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℤ, (I ^ d.2.val).re = a ∧ (I ^ d.2.val).im = b ∧
      crossingIndex (lensEdge p α d).1 = crossingIndex d.1 + a + crossingIndex α * b := by
    have h := crossingIndex_lensEdge_fst (α := α) d
    obtain ⟨k, j⟩ := d
    fin_cases j
    · exact ⟨1, 0, by simp [ZMod.val], by simp [ZMod.val], h.trans (by
        change crossingIndex k + ((0 : ZMod p) - -1) = _; push_cast; ring)⟩
    · exact ⟨0, 1, by simp [ZMod.val], by simp [ZMod.val], h.trans (by
        change crossingIndex k + ((-1 : ZMod p) - (-1 - crossingIndex α)) = _; push_cast; ring)⟩
    · exact ⟨-1, 0, by simp [ZMod.val], by simp [ZMod.val], h.trans (by
        change crossingIndex k + (-1 - crossingIndex α - -crossingIndex α) = _; push_cast; ring)⟩
    · exact ⟨0, -1, by simp [ZMod.val, pow_succ], by simp [ZMod.val, pow_succ], h.trans (by
        change crossingIndex k + (-crossingIndex α - 0) = _; push_cast; ring)⟩
  refine point_eq_iff.2 ⟨(d.1.val : ℤ) + a - ((lensEdge p α d).1.val : ℤ), b, ?_, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [crossingIndex] at hab hα
    push_cast
    rw [hab]
    linear_combination (b : ZMod p) * hα
  · simp only [add_re, center_re, ha]
    push_cast
    ring
  · simp only [add_im, center_im, hb]
    ring

/-- A quarter of a small disc at a crossing lies in the square of that corner. -/
theorem point_center_add_mem {α : Fin p} (hα : crossingIndex α * (q : ZMod p) = -1)
    (d : Fin p × ZMod 4) {z : ℂ} (hz : z ∈ sector d.2) :
    point p q (center d.1 + ((1 / 4 : ℝ) : ℂ) * z) ∈ squareImage q (squareIndex α d) := by
  obtain ⟨hn, hj⟩ := hz
  obtain ⟨x1, x2⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt hn)
  obtain ⟨y1, y2⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt hn)
  have hup : ∀ x : ℂ, point p q (x + ⟨-((α.val : ℤ) : ℝ), 1⟩) = point p q x := fun x =>
    point_eq_iff.2 ⟨-(α.val : ℤ), 1, by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [crossingIndex] at hα
      push_cast
      linear_combination hα, by simp, by simp⟩
  obtain ⟨k, j⟩ := d
  fin_cases j
  · obtain ⟨h1, h2⟩ := (quarter_zero_iff z).1 hj
    refine point_mem_squareImage (r := (k.val : ℤ))
      (by change _ = crossingIndex k + 0; simp [crossingIndex]) ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [center] <;> linarith
  · obtain ⟨h1, h2⟩ := (quarter_one_iff z).1 hj
    refine point_mem_squareImage (r := (k.val : ℤ) - 1)
      (by change _ = crossingIndex k + -1; simp [crossingIndex, sub_eq_add_neg])
      ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [center] <;> linarith
  · obtain ⟨h1, h2⟩ := (quarter_two_iff z).1 hj
    rw [← hup]
    refine point_mem_squareImage (r := (k.val : ℤ) - 1 - α.val)
      (by change _ = crossingIndex k + (-1 - crossingIndex α); simp [crossingIndex]; ring)
      ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [center] <;> linarith
  · obtain ⟨h1, h2⟩ := (quarter_three_iff z).1 hj
    rw [← hup]
    refine point_mem_squareImage (r := (k.val : ℤ) - α.val)
      (by change _ = crossingIndex k + -crossingIndex α; simp [crossingIndex, sub_eq_add_neg])
      ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [center] <;> linarith

/-- The angle coordinates are injective on every translate of the disc of radius `1 / 4`. -/
theorem injOn_point_add (z₀ : ℂ) :
    InjOn (fun z => point p q (z₀ + ((1 / 4 : ℝ) : ℂ) * z)) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz w hw h
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  obtain ⟨a1, a2⟩ := abs_le.1 ((abs_re_le_norm z).trans hz1)
  obtain ⟨b1, b2⟩ := abs_le.1 ((abs_re_le_norm w).trans hw1)
  obtain ⟨c1, c2⟩ := abs_le.1 ((abs_im_le_norm z).trans hz1)
  obtain ⟨d1, d2⟩ := abs_le.1 ((abs_im_le_norm w).trans hw1)
  have h4 : ((1 / 4 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by norm_num)
  refine mul_left_cancel₀ h4 (add_left_cancel (a := z₀) (eq_of_point_eq h.symm ?_ ?_).symm)
  · rw [abs_lt]; simp only [add_re, re_ofReal_mul]; constructor <;> linarith
  · rw [abs_lt]; simp only [add_im, im_ofReal_mul]; constructor <;> linarith

/-- A chart of the torus onto the open unit disc centred at any point, in which the angle
coordinates are affine of scale `1 / 4`. -/
theorem exists_chart [T2Space (LensSpace p q)] (z₀ : ℂ) :
    ∃ c : OpenPartialHomeomorph ↥(lowerPiece p q ∩ upperPiece p q) ℂ, c.target = Metric.ball 0 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((c.symm z : ↥(lowerPiece p q ∩ upperPiece p q)) : LensSpace p q) =
          point p q (z₀ + ((1 / 4 : ℝ) : ℂ) * z) := by
  let B : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hB : Nonempty B := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
  let a : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ((1 / 4 : ℝ) : ℂ) (ofReal_ne_zero.2 (by norm_num))).trans
    (Homeomorph.addLeft z₀)
  have ha : ∀ z, a z = z₀ + ((1 / 4 : ℝ) : ℂ) * z := fun z => rfl
  let e : B → ↥(lowerPiece p q ∩ upperPiece p q) :=
    fun z => ⟨point p q (z₀ + ((1 / 4 : ℝ) : ℂ) * z), point_mem _⟩
  have he : IsOpenEmbedding e := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact ((continuous_point (p := p) (q := q)).comp
      (a.continuous.comp continuous_subtype_val)).subtype_mk _
    · intro z z' h
      exact Subtype.ext (injOn_point_add z₀ (Metric.ball_subset_closedBall z.2)
        (Metric.ball_subset_closedBall z'.2) (congrArg Subtype.val h))
    · exact (isOpenMap_point (p := p) (q := q)).comp (a.isOpenMap.comp B.2.isOpenMap_subtype_val)
  refine ⟨(he.toOpenPartialHomeomorph e).symm.trans (B.openPartialHomeomorphSubtypeCoe hB),
    ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    rfl
  · have h1 : (B.openPartialHomeomorphSubtypeCoe hB).symm z = ⟨z, hz⟩ :=
      (B.openPartialHomeomorphSubtypeCoe hB).left_inv (x := ⟨z, hz⟩) (mem_univ _)
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply, h1]
    rfl

/-- The arc leaving the crossing of `d` along the end `d` (`s = 0`) and its push-offs to the left
(`0 < s`), in angle coordinates. -/
def arc (d : Fin p × ZMod 4) (t s : ℝ) : ℂ :=
  center d.1 + (((t + s / 12 * (1 - 2 * t) : ℝ) : ℂ) + ((s / 12 : ℝ) : ℂ) * I) * I ^ d.2.val

omit [NeZero p] in
/-- The arcs depend continuously on the two parameters. -/
theorem continuous_arc (d : Fin p × ZMod 4) : Continuous (Function.uncurry (arc d)) := by
  change Continuous fun q : ℝ × ℝ => center d.1 +
    (((q.1 + q.2 / 12 * (1 - 2 * q.1) : ℝ) : ℂ) + ((q.2 / 12 : ℝ) : ℂ) * I) * I ^ d.2.val
  fun_prop

omit [NeZero p] in
/-- The push-off of an arc starts in the corner of the end. -/
theorem exists_sector_arc_zero (d : Fin p × ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ z ∈ sector d.2, center d.1 + ((1 / 4 : ℝ) : ℂ) * z = arc d 0 s := by
  have h1 : (((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ d.2.val * (-I) ^ d.2.val =
      ((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I := by
    rw [mul_assoc, ← mul_pow]
    simp
  refine ⟨(((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ d.2.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  · rw [h1]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    linarith [hs.1]
  · rw [h1]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    linarith [hs.1]
  · rw [arc]
    push_cast
    ring

/-- The push-off of an arc ends in the next corner. -/
theorem exists_sector_arc_one {α : Fin p} (hα : crossingIndex α * (q : ZMod p) = -1)
    (d : Fin p × ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ z ∈ sector (d.2 + 1),
      point p q (center (lensEdge p α d).1 + ((1 / 4 : ℝ) : ℂ) * z) = point p q (arc d 1 s) := by
  have h4 : (-I) ^ 4 = 1 := by
    rw [neg_pow, I_pow_four]
    norm_num
  have h1 : ((-(s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ d.2.val * (-I) ^ (d.2 + 1).val =
      ((s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I := by
    rw [pow_val_add_of_pow_four h4, show (1 : ZMod 4).val = 1 from rfl, pow_one,
      mul_assoc, ← mul_assoc (I ^ d.2.val), ← mul_pow]
    simp only [mul_neg, I_mul_I, neg_neg, one_pow, one_mul]
    ring_nf
    rw [I_sq]
    ring
  refine ⟨((-(s / 3 : ℝ) : ℂ) + ((s / 3 : ℝ) : ℂ) * I) * I ^ d.2.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_pow, norm_I, one_pow, mul_one]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  · rw [h1]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    linarith [hs.1]
  · rw [h1]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    linarith [hs.1]
  · rw [← point_center_add_I_pow hα, arc]
    congr 1
    push_cast
    ring

/-- Near a crossing the circles are the two axes, and only there do they meet. -/
theorem point_center_add_mem_range (hq : IsCoprime (p : ℤ) q) (k : Fin p) {z : ℂ} :
    (|z.im| < 1 → (point p q (center k + z) ∈ range (Function.uncurry (lower p q)) ↔ z.im = 0)) ∧
      (|z.re| < 1 → (point p q (center k + z) ∈ range (Function.uncurry (upper p q)) ↔ z.re = 0)) :=
        by
  constructor <;> intro h <;> rw [abs_lt] at h
  · rw [point_mem_range_lower hq, add_im, center_im, zero_add]
    exact ⟨fun ⟨l, hl⟩ => by rw [hl, int_eq_zero_of_lt hl h.1 h.2, Int.cast_zero],
      fun h => ⟨0, by simp [h]⟩⟩
  · rw [point_mem_range_upper, add_re, center_re]
    refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨k.val, by simp [h]⟩⟩
    have := int_eq_zero_of_lt (k := l - (k.val : ℤ)) (x := z.re) (by push_cast; linarith) h.1 h.2
    obtain rfl : l = (k.val : ℤ) := by omega
    push_cast at hl
    linarith

/-- The common points of the two circles are the crossings. -/
theorem mem_range_center_iff (hq : IsCoprime (p : ℤ) q) (y : LensSpace p q) :
    y ∈ range (fun k : Fin p => point p q (center k)) ↔
      y ∈ range (Function.uncurry (lower p q)) ∧ y ∈ range (Function.uncurry (upper p q)) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(point_mem_range_lower hq).2 ⟨0, by simp [center]⟩,
      point_mem_range_upper.2 ⟨k.val, by simp [center]⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨i, u⟩, rfl⟩ := h1
    obtain ⟨a, -, ha⟩ := exists_angle (p := p) u
    have he : Function.uncurry (lower p q) (i, u) = point p q (a : ℂ) := by
      simp [point, lower, ha]
    rw [he] at h2 ⊢
    obtain ⟨m, hm⟩ := point_mem_range_upper.1 h2
    rw [ofReal_re] at hm
    obtain ⟨k, hk⟩ := crossingIndex_surjective (m : ZMod p)
    refine ⟨k, point_eq_iff.2 ⟨(k.val : ℤ) - m, 0, ?_, ?_, by simp [center]⟩⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [show (k.val : ZMod p) = (m : ZMod p) from hk]
      ring
    · rw [center_re, ofReal_re, hm]
      push_cast
      ring

/-- Different crossings are different points. -/
theorem injective_point_center (hq : IsCoprime (p : ℤ) q) :
    Function.Injective fun k : Fin p => point p q (center k) := by
  intro a b h
  obtain ⟨k, l, hkl, hk, hl⟩ := point_eq_iff.1 h
  simp only [center_re, center_im, zero_add] at hk hl
  obtain rfl : l = 0 := by exact_mod_cast hl.symm
  have hk' : (a.val : ℤ) = b.val + k := by exact_mod_cast hk
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (hq.dvd_of_dvd_mul_left (show (p : ℤ) ∣ q * k by simpa using hkl))
  refine crossingIndex_injective ?_
  have h3 : ((a.val : ℤ) : ZMod p) = ((b.val + k : ℤ) : ZMod p) := by rw [hk']
  push_cast at h2 h3
  simpa [crossingIndex, h2] using h3

/-- The code with `p` squares is read off the standard diagram of `L(p, q)`, with the basepoint in
the square `0`. -/
theorem isCellCode [T2Space (LensSpace p q)] (hq : IsCoprime (p : ℤ) q) {α : Fin p}
    (hα : crossingIndex α * (q : ZMod p) = -1) :
    IsCellCode (lowerPiece p q ∩ upperPiece p q) (Function.uncurry (lower p q))
      (Function.uncurry (upper p q)) (point p q ⟨1 / 2, 1 / 2⟩) (lensEdge p α) (fun _ => 0)
      (squareBase α) := by
  choose c hct hcs using fun k : Fin p => exists_chart (p := p) (q := q) (center k)
  have hw0 : point p q ⟨1 / 2, 1 / 2⟩ ∈ squareImage q (0 : ZMod p) :=
    point_mem_squareImage (r := 0) (by simp) ⟨⟨by simp, by norm_num⟩, by norm_num, by norm_num⟩
  have hball : ∀ (r : ℝ) (n : ℕ), r ∈ Ioo (0 : ℝ) 1 → (r : ℂ) * I ^ n ∈ Metric.ball (0 : ℂ) 1 :=
    fun r n hr => by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_I, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
  have hsec : ∀ {j : ZMod 4} {z : ℂ}, z ∈ sector j → z ∈ Metric.ball (0 : ℂ) 1 :=
    fun h => mem_ball_zero_iff.2 h.1
  have hcorner : ∀ d : Fin p × ZMod 4, cornerSet (c d.1) d.2 ⊆ squareImage q (squareIndex α d) := by
    rintro d _ ⟨z, hz, rfl⟩
    beta_reduce
    rw [hcs d.1 z (hsec hz)]
    exact point_center_add_mem hα d hz
  have hcne : ∀ d : Fin p × ZMod 4, (cornerSet (c d.1) d.2).Nonempty := fun d => by
    obtain ⟨z, hz, -⟩ := exists_sector_arc_zero d (s := 1) ⟨one_pos, le_rfl⟩
    exact ⟨_, z, hz, rfl⟩
  have hcirc : ∀ k : Fin p, (∃ u, Function.uncurry (lower p q) (0, u) = point p q (center k)) ∧
      ∃ u, Function.uncurry (upper p q) (0, u) = point p q (center k) := fun k => by
    obtain ⟨⟨⟨i, u⟩, hu⟩, ⟨j, v⟩, hv⟩ := (mem_range_center_iff hq _).1 ⟨k, rfl⟩
    exact ⟨⟨u, hu⟩, v, hv⟩
  refine
    ⟨fun k => point p q (center k), c, ⟨injective_point_center hq, mem_range_center_iff hq⟩, hcirc,
    fun k => ⟨hct k, ?_, fun z hz => ?_⟩, fun k k' => ?_,
    fun d => ⟨lensEdge_lensEdge d, lensEdge_ne d, fun t s => point p q (arc d t s),
      ((continuous_point (p := p) (q := q)).comp (continuous_arc d)).continuousOn, ?_, ?_,
      fun t ht => ⟨?_, ?_⟩, ⟨1 / 8, by norm_num, fun t ht => ?_⟩,
      ⟨1 / 8, by norm_num, fun t ht => ?_⟩,
      fun s hs => ⟨?_, ?_, fun t ht => ⟨point_mem _, ?_⟩⟩⟩,
    ⟨⟨point_mem _, point_notMem_of_mem_square hq (r := 0)
      ⟨⟨by simp, by norm_num⟩, by norm_num, by norm_num⟩⟩, fun d => ?_⟩,
    fun d _ => ?_, fun y hy _ => ?_⟩
  · rw [hcs k 0 (Metric.mem_ball_self one_pos), mul_zero, add_zero]
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [hcs k z hz, (point_center_add_mem_range hq k).1 ?_, (point_center_add_mem_range hq k).2 ?_,
      im_ofReal_mul, re_ofReal_mul]
    · simp
    · rw [re_ofReal_mul, abs_mul]
      norm_num
      linarith [Complex.abs_re_le_norm z]
    · rw [im_ofReal_mul, abs_mul]
      norm_num
      linarith [Complex.abs_im_le_norm z]
  · refine ⟨fun t z => point p q ((((1 - t : ℝ) : ℂ) * center k + (t : ℂ) * center k') +
      ((1 / 4 : ℝ) : ℂ) * z),
      ((continuous_point (p := p) (q := q)).comp (by fun_prop)).continuousOn,
      fun t _ => ⟨(injOn_point_add _).mono Metric.ball_subset_closedBall,
        fun _ _ => point_mem _⟩, fun z hz => ⟨?_, ?_⟩⟩
    · rw [hcs k z hz]; simp
    · rw [hcs k' z hz]; simp
  · change point p q (arc d 0 0) = _
    simp [arc]
  · change point p q (arc d 1 0) = point p q (center (lensEdge p α d).1)
    have h := point_center_add_I_pow hα d 0
    rw [add_zero, add_zero] at h
    rw [← h, arc]
    simp
  · have h2 := abs_re_im_mul_I_pow (t : ℂ) d.2.val
    rw [ofReal_re, ofReal_im, abs_zero, abs_of_pos ht.1] at h2
    have he : arc d t 0 = center d.1 + (t : ℂ) * I ^ d.2.val := by simp [arc]
    beta_reduce
    rw [he]
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (((point_center_add_mem_range hq d.1).1 (by rw [h4]; norm_num)).2
        (abs_eq_zero.1 h4))
    · exact Or.inr (((point_center_add_mem_range hq d.1).2 (by rw [h3]; norm_num)).2
        (abs_eq_zero.1 h3))
  · intro h
    obtain ⟨h5, h6⟩ := (mem_range_center_iff hq _).1 h
    have h2 := abs_re_im_mul_I_pow (t : ℂ) d.2.val
    rw [ofReal_re, ofReal_im, abs_zero, abs_of_pos ht.1] at h2
    have he : arc d t 0 = center d.1 + (t : ℂ) * I ^ d.2.val := by simp [arc]
    beta_reduce at h5 h6
    rw [he] at h5 h6
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [((point_center_add_mem_range hq d.1).2 (by rw [h3]; exact ht.2)).1 h6, abs_zero] at h3
      linarith [ht.1]
    · rw [((point_center_add_mem_range hq d.1).1 (by rw [h4]; exact ht.2)).1 h5, abs_zero] at h4
      linarith [ht.1]
  · refine ⟨4 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    beta_reduce
    rw [hcs d.1 _ (hball _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩), arc]
    congr 1
    push_cast
    ring
  · refine ⟨4 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    beta_reduce
    rw [hcs _ _ (hball _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩), lensEdge_snd,
      ← point_center_add_I_pow hα, arc, pow_val_add_of_pow_four I_pow_four,
      show (2 : ZMod 4).val = 2 from rfl, I_sq]
    congr 1
    push_cast
    ring
  · obtain ⟨z, hz, he⟩ := exists_sector_arc_zero d hs
    refine ⟨z, hz, ?_⟩
    beta_reduce
    rw [hcs d.1 z (hsec hz), he]
  · obtain ⟨z, hz, he⟩ := exists_sector_arc_one hα d hs
    rw [faceNext_lensEdge_snd]
    refine ⟨z, hz, ?_⟩
    beta_reduce
    change (((c (lensEdge p α d).1).symm z : _) : LensSpace p q) = _
    rw [hcs _ z (hsec hz), he]
  · have hA0 : 0 < t + s / 12 * (1 - 2 * t) := by nlinarith [ht.1, ht.2, hs.1, hs.2]
    have hA1 : t + s / 12 * (1 - 2 * t) < 1 := by nlinarith [ht.1, ht.2, hs.1, hs.2]
    have hB0 : 0 < s / 12 := by linarith [hs.1]
    have hB1 : s / 12 < 1 := by linarith [hs.2]
    have h2 := abs_re_im_mul_I_pow
      (((t + s / 12 * (1 - 2 * t) : ℝ) : ℂ) + ((s / 12 : ℝ) : ℂ) * I) d.2.val
    rw [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero,
      mul_one, add_zero, zero_add, abs_of_pos hA0, abs_of_pos hB0] at h2
    beta_reduce
    rw [arc]
    rintro (h | h) <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [((point_center_add_mem_range hq d.1).1 (by rw [h4]; exact hB1)).1 h, abs_zero] at h4
      linarith
    · rw [((point_center_add_mem_range hq d.1).1 (by rw [h4]; exact hA1)).1 h, abs_zero] at h4
      linarith
    · rw [((point_center_add_mem_range hq d.1).2 (by rw [h3]; exact hA1)).1 h, abs_zero] at h3
      linarith
    · rw [((point_center_add_mem_range hq d.1).2 (by rw [h3]; exact hB1)).1 h, abs_zero] at h3
      linarith
  · rw [region_eq hq hw0, mem_squareBase]
    constructor
    · intro h; rw [← h]; exact hcorner d
    · intro h
      obtain ⟨y, hy⟩ := hcne d
      exact squareImage_unique hq (hcorner d hy) (h hy)
  · obtain ⟨y, hy⟩ := hcne d
    refine ⟨y, ?_, ?_⟩
    · rw [region_eq hq (hcorner d hy)]; exact hcorner d
    · rw [region_eq hq (hcorner d hy)]; exact nonempty_homeomorph_squareImage _
  · obtain ⟨z, -, rfl⟩ := exists_point_eq hy.1
    obtain ⟨ρ, hρ⟩ := exists_mem_squareImage hq hy.2
    obtain ⟨k, hk⟩ := crossingIndex_surjective ρ
    refine ⟨(k, 0), ?_⟩
    rw [region_eq hq hρ]
    have h : squareIndex α (k, (0 : ZMod 4)) = ρ := by simp [squareIndex, quarterShift, hk]
    rw [← h]
    exact hcorner (k, 0)

end LensTorus

/-- **Lens spaces have hat Floer homology of dimension `p`**: for coprime `p ≥ 1` and `q` the
homology of the code with `p` squares is a hat Heegaard Floer homology of `L(p, q)`. -/
theorem exists_isHatHomology_lensSpace (p : ℕ) [NeZero p] (q : ℤ) (hq : IsCoprime (p : ℤ) q)
    [T2Space (Manifold3.LensSpace p q)] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      IsHatHomology (Manifold3.LensSpace p q) V ∧ Module.finrank (ZMod 2) V = p := by
  obtain ⟨u, v, huv⟩ := hq
  obtain ⟨α, hα⟩ := crossingIndex_surjective ((-v : ℤ) : ZMod p)
  have h1 : ((v : ℤ) : ZMod p) * (q : ZMod p) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) huv
    push_cast at h
    rwa [ZMod.natCast_self, mul_zero, zero_add] at h
  have hα' : crossingIndex α * (q : ZMod p) = -1 := by
    rw [hα]; push_cast; rw [neg_mul, h1]
  have hunit : IsUnit (crossingIndex α) :=
    .of_mul_eq_one (-(q : ZMod p)) (by rw [mul_neg, hα', neg_neg])
  exact ⟨hatHomology (lensEdge p α) (fun _ => (0 : Fin 1)) (squareBase α), inferInstance,
    inferInstance, ⟨1, _, _, _, _, _, p, _, _, _, LensTorus.isHeegaardDiagram ⟨u, v, huv⟩,
      LensTorus.isCellCode ⟨u, v, huv⟩ hα', hasBigonSquareFaces_squareBase,
      isAdmissibleCode_squareBase hunit, ⟨LinearEquiv.refl _ _⟩⟩,
    finrank_hatHomology_squareBase hunit⟩

end HeegaardFloer

end
